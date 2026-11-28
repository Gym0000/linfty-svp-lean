import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Prepare

/-! # The `.reportUpdate` invocation through the frozen call contract

Legacy `Update.priced_call` with the concrete candidate replaced by
`s.CallAt .reportUpdate`. The journal is consumed and stepped by the child.
The descriptor stash `[w.hi, w.hi+6)` (above the virtual window) supplies the
six words appended to the child packet. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination
open Main.Impl.Terminal.Packet (Stored)

theorem stored_of_array {F G H : HProp} {base : ℕ} {xs : List ℤ} {m : Memory}
    (h : holds (F ∗ (G ∗ (IsArray base xs ∗ H))) m) : Stored m base xs := by
  intro i hi
  refine holds_read (holds_left (holds_right (holds_right h))) (fun l hl => ?_)
  rw [show l = _ from hl]
  simp [Heap.slice, cellRange, hi]

theorem High.journal (P : Prices) (a : Input) (j : Journal a.n) : High (journalRep P a j) := by
  intro h hh i hi
  obtain ⟨_,_,_,_,body⟩ := hh
  have lb : 257 < P.logBase a := by
    unfold Prices.logBase cap; have := Nat.one_le_two_pow (n := 0); omega
  exact ((High.array _ lb).sep (High.junk _ (by omega))) h body i hi

def updatePacket {a : Input} (b : Candidate a.B) (x : Vec a.n) : List ℤ :=
  (Main.Request.update b x).payload

def UpdatePre (P : Prices) (a : Input) (w : Window) (R : HProp) (p : Main.Request a .terminal)
    (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n) (temp dst left : ℕ) (m : Memory) : Prop :=
  Owns w (journalRep P a j ∗ (IsArray w.hi (P.handle a) ∗ R)) m ∧
    Wallet a w p dst (2*a.n) left m ∧ m 7 = (childWindow p w (Site.spill p)).ptr ∧
    m 16 = (temp : ℤ) ∧ m 18 = ((updatePacket b x).length : ℤ) ∧ Stored m temp (updatePacket b x)

def updateFee (a : Input) (cb : ℕ) : ℕ :=
  (8*(2+2*a.n*a.n+4*a.n)+12+(15+(20+0))) + ((enterOps+2*cb+leaveOps) + (8*(2*a.n)+23))

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
