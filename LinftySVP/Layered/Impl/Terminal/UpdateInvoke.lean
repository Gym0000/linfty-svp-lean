import LinftySVP.Layered.Impl.Terminal.BudgetInvoke
import LinftySVP.Layered.Impl.Terminal.Report

/-! A complete candidate update at reportUpdate. The invocation uses the
current report IDs and commits its own returned coordinates before advancing. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Update
open Algorithm Structured Model Kit Moments

structure ReturnState {a : Input} (p : Request a .terminal) (w c : Window) (dst : ℕ)
    (best : Candidate a.B) (before after : Memory) : Prop where
  input : Packet.Stored after w.ptr ((p.payload.length : ℤ)::p.payload)
  saved : ∀ j, Frame.spill p w ≤ j → j < c.ptr-1 →
    (j < dst ∨ dst+(wordsV best.val).length ≤ j) → after j = before j
  incumbent : Packet.Stored after dst (wordsV best.val)
  source : after 16 = dst
  count : after 18 = (wordsV best.val).length
  success : after 25 = 0
  flag : after 3 = 1
  parent : after 0 = w.ptr
  breakReg : after 1 = 257
  top : after 2 = w.hi
  brk : after 257 = (Frame.spill p w : ℤ)

private theorem before_prepare {w c : Window} {old new : Memory} {n : ℕ}
    (frame : SameOutside (prepareWrites c n) old new) {i : ℕ} (lo : w.ptr ≤ i) (lt : i < c.ptr-1) :
    new i = old i := by
  have high := w.above
  apply frame
  simp [prepareWrites,headerWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_Ico]
  omega

private theorem prepare_subset {w c : Window} {n : ℕ} (gap : w.ptr < c.ptr-1) (fit : c.ptr+1+n ≤ w.hi) :
    prepareWrites c n ⊆ footprint w := by
  intro i hi
  simp [prepareWrites,headerWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_Ico] at hi
  simp [footprint]; omega

open private doneWrites from LinftySVP.Layered.Impl.Terminal.UpdateReturn

private theorem receive_outside {w : Window} {dst n i : ℕ} (lo : w.ptr ≤ i) (out : i < dst ∨ dst+n ≤ i) :
    i ∉ receiveWrites dst n := by
  have high := w.above
  simp [receiveWrites,reloadWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,doneWrites,Finset.mem_Ico]
  omega

private theorem receive_subset {w : Window} {dst n : ℕ} (lo : w.ptr ≤ dst) (hi : dst+n ≤ w.hi) :
    receiveWrites dst n ⊆ footprint w := by
  intro i inside
  simp [receiveWrites,reloadWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,doneWrites,Finset.mem_Ico] at inside
  simp [footprint]; omega

end LinftySVP.Layered.Main.Impl.Terminal.Update
