import LinftySVP.Layered.Impl.ReduceBasis.MVExactHeadersV3
import LinftySVP.Layered.Impl.ReduceBasis.MVExactRestoreV2

/-! Uniform caller control storage at the real large-child boundary.
Only the seven initialized values, layout and child return words determine
these budgets. Neither a full-memory completion nor a Replay is required. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (number code)

def writePark (i : ℕ) (r : R) : Text := block [.const 155 i,.add 155 151 155,.store 155 r]
def parkWrites (p : ℕ) : Finset ℕ := {151,155} ∪ Finset.Ico p (p+7)
def Controls (saved : Fin 7 → ℤ) (u : Memory) : Prop :=
  ∀ i : Fin 7, u (number (3+i.val))=saved i
def ParkedControls (p : ℕ) (saved : Fin 7 → ℤ) (u : Memory) : Prop :=
  ∀ i : Fin 7, u (p+i.val)=saved i

theorem write_park (p i : ℕ) (r : R) (z : ℤ) (nr : r.val≠155) :
    Rule (writePark i r) {155,p+i} [reg 151 p,scalar r.val z] [scalar (p+i) z] :=
  write_register_offset p i 151 r z (by decide) nr

local macro "park_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "park_sub" : tactic => `(tactic|
  (intro q h; simp [parkWrites] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· park_reads); (· park_sub)))
private theorem park_rule (parent p : ℕ) (saved : Fin 7 → ℤ)
    (hf : 257<parent) (hp : 257<p) :
    Rule (code ConditionProgram.park) (parkWrites p)
      [reg 14 parent,field parent 11 p,scalar 14 (saved 0),scalar 15 (saved 1),
        scalar 16 (saved 2),scalar 17 (saved 3),scalar 18 (saved 4),scalar 19 (saved 5),scalar 24 (saved 6)]
      [scalar p (saved 0),scalar (p+1) (saved 1),scalar (p+2) (saved 2),scalar (p+3) (saved 3),
        scalar (p+4) (saved 4),scalar (p+5) (saved 5),scalar (p+6) (saved 6)] := by
  change Rule (seqs [readParent 11 151,writePark 0 14,writePark 1 15,writePark 2 16,
    writePark 3 17,writePark 4 18,writePark 5 19,writePark 6 24]) _ _ _
  apply beginRule
  adv (read_parent parent 11 p 151 hf)
  adv (write_park p 0 14 (saved 0) (by decide))
  adv (write_park p 1 15 (saved 1) (by decide))
  adv (write_park p 2 16 (saved 2) (by decide))
  adv (write_park p 3 17 (saved 3) (by decide))
  adv (write_park p 4 18 (saved 4) (by decide))
  adv (write_park p 5 19 (saved 5) (by decide))
  adv (write_park p 6 24 (saved 6) (by decide))
  exact finishRule (by park_reads)

def receiveHeadParts : List Text := [SlideWorkspace.get 12 216,SlideWorkspace.get 13 217,
  SlideWorkspace.get 10 230,SlideWorkspace.get 16 232]
def receiveHeadWrites : Finset ℕ := {155,216,217,230,232}

structure ChildFields (p ops peak ans count : ℕ) (u : Memory) : Prop where
  ptr : u 14=(p : ℤ)
  ops : u (p+12)=(ops : ℤ)
  peak : u (p+13)=(peak : ℤ)
  answer : u (p+10)=(ans : ℤ)
  count : u (p+16)=(count : ℤ)

def Received (ops peak ans count : ℕ) (u : Memory) : Prop :=
  u 216=(ops : ℤ) ∧ u 217=(peak : ℤ) ∧ u 230=(ans : ℤ) ∧ u 232=(count : ℤ)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· park_reads); (· decide)))
private theorem receive_head (p ops peak ans count : ℕ) (hp : 257<p) :
    Paid (code (seqs receiveHeadParts)) receiveHeadWrites
      (ChildFields p ops peak ans count) (Received ops peak ans count) 12 := by
  have raw : Rule (code (seqs receiveHeadParts)) receiveHeadWrites
      [reg 14 p,field p 12 ops,field p 13 peak,field p 10 ans,field p 16 count]
      [reg 216 ops,reg 217 peak,reg 230 ans,reg 232 count] := by
    change Rule (seqs [readParent 12 216,readParent 13 217,readParent 10 230,readParent 16 232]) _ _ _
    apply beginRule
    adv₂ (read_parent p 12 ops 216 hp)
    adv₂ (read_parent p 13 peak 217 hp)
    adv₂ (read_parent p 10 ans 230 hp)
    adv₂ (read_parent p 16 count 232 hp)
    exact finishRule (by park_reads)
  apply SlideStraightCost.paid (ok := by rfl)
  exact raw.weaken (fun u h => by
    simpa only [known_cons,known_nil,and_true,reg,field,scalar_holds] using
      And.intro h.ptr ⟨h.ops,h.peak,h.answer,h.count⟩)
    (fun v h => by simpa only [Received,known_cons,known_nil,and_true,reg,scalar_holds] using h)

def receiveReadRestore : Text := .seq (code (seqs receiveHeadParts)) (code (seqs ConditionBank.restoreParts))

/-- Read the real returned frame before restoring the caller; preserve the
four return words through the very same 21-step restoration path. -/
theorem receive_restore_uniform (p ops peak ans count : ℕ) (saved : Fin 7 → ℤ) (hp : 257<p) :
    Paid receiveReadRestore (receiveHeadWrites ∪ restoreWrites)
      (fun u => ChildFields (p+7) ops peak ans count u ∧ ParkedControls p saved u)
      (fun v => Controls saved v ∧ Received ops peak ans count v) 33 := by
  obtain ⟨a,head⟩ := receive_head (p+7) ops peak ans count (by omega)
  obtain ⟨b,restore⟩ := restore_uniform p hp saved
  refine ⟨a.join b,fun w fit u pre => ?_⟩
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,i,first,pi,fr,got⟩ := head w af u pre.1
  have savedAt : ParkedControls p saved v := fun j =>
    (fr _ (by simp [receiveHeadWrites]; omega)).trans (pre.2 j)
  obtain ⟨z,j,last,pj,fz,back⟩ := restore w bf v ⟨((fr 14 (by decide)).trans pre.1.ptr),savedAt⟩
  exact ⟨z,_,first.seq last,by omega,
    (fr.mono Finset.subset_union_left).trans (fz.mono Finset.subset_union_right),back,
    (fz 216 (by decide)).trans got.1,(fz 217 (by decide)).trans got.2.1,
    (fz 230 (by decide)).trans got.2.2.1,(fz 232 (by decide)).trans got.2.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
