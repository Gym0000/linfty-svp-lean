import LinftySVP.Layered.Impl.ReduceBasis.MVHeapReads
import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxBody
import LinftySVP.Layered.Impl.ReduceBasis.MVArrayViews
import LinftySVP.Layered.Impl.ReduceBasis.MVSeed
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPWork

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def coreRegs : Finset ℕ := Relax.registers ∪ {181,182,183,184,196,200,201}
def tableWords (d n tb : ℕ) := words tb (n*(d+1))
def auxWords (d n trial tb : ℕ) := words trial d ∪ tableWords d n tb
def coreWords (d n zp trial tb : ℕ) := words zp d ∪ auxWords d n trial tb
def coreWrites (d n zp trial tb : ℕ) := coreRegs ∪ coreWords d n zp trial tb
def probeRegs : Finset ℕ := insert 184 Relax.registers
def probeWrites (d n trial tb : ℕ) := probeRegs ∪ auxWords d n trial tb
def neighborRegs := cursors 200 201 ∪ probeRegs
def neighborWrites (d n trial tb : ℕ) := neighborRegs ∪ auxWords d n trial tb

structure Frame {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ) (a : Memory) : Prop where
  input : Face.Input B t V p s tp vp a
  layout : Walk.Arrangement B V p s tp vp zp dp
  ordered : dp+d≤tb
  currentPtr : a current.val=(zp : ℤ)
  trialPtr : a trial.val=(dp : ℤ)
  tablePtr : a table.val=(tb : ℤ)
  cap : a slots.val=(n : ℤ)

theorem Frame.high {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    {i} (w : i∈coreWords d n zp dp tb) : zp ≤ i := by
  have z := h.layout.residual; have b := h.ordered
  simp [coreWords,auxWords,words,tableWords] at w; omega

theorem Frame.reg {m d B t V p s tp vp zp dp tb n a b} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (fr : SameOutside (coreWrites d n zp dp tb) a b) (r : R) (free : r.val∉coreRegs) : b r.val=a r.val := by
  apply fr
  apply Finset.notMem_union.mpr
  refine ⟨free,fun hit => ?_⟩
  have := h.high hit; have := h.layout.above; have := r.isLt; omega

theorem Frame.keep {m d B t V p s tp vp zp dp tb n a b} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (fr : SameOutside (coreWrites d n zp dp tb) a b) : Frame B t V p s tp vp zp dp tb n b :=
  ⟨h.input.before h.layout fr (by decide) (by decide) (fun _ e => h.high e),h.layout,h.ordered,
    (h.reg fr _ (by decide)).trans h.currentPtr,(h.reg fr _ (by decide)).trans h.trialPtr,
    (h.reg fr _ (by decide)).trans h.tablePtr,(h.reg fr _ (by decide)).trans h.cap⟩

theorem Frame.prices {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a) :
    Prices B t p s tp a := ⟨h.input.matrix,h.input.point,h.input.pointPtr,h.input.basisWidth,h.input.pointWidth,h.input.literals⟩

theorem Frame.relaxLayout {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (i : Fin V.length) : Relax.Placement B p s tp zp (vp+i.val*d) dp tb := by
  have ord := h.layout.residual
  have lim := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at lim
  exact ⟨fun r j => (h.layout.basis r j).trans_le (by omega),by have := h.layout.point; omega,
    ord,by have := h.layout.facets; omega,by have := h.layout.above; omega,h.ordered⟩

theorem probe_sub (d n dp tb : ℕ) : probeWrites d n dp tb⊆neighborWrites d n dp tb :=
  Finset.union_subset_union Finset.subset_union_right (by rfl)
theorem neighbor_sub (d n zp dp tb : ℕ) : neighborWrites d n dp tb⊆coreWrites d n zp dp tb :=
  Finset.union_subset_union (by decide : neighborRegs⊆coreRegs) Finset.subset_union_right

theorem relax_sub {m d} (B : Mat m d) (t : Point m) (q : ℚ) (A : Table d) (z : Coeff d) (dp tb : ℕ) :
    Relax.changes B t q A z dp tb ⊆ probeWrites d A.size dp tb := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · rcases Finset.mem_union.mp h with reg|w
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem reg)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ w)
  · rcases Finset.mem_union.mp h with reg|arr
    · exact Finset.mem_union_left _ ((by decide : insert 190 vecTemps⊆probeRegs) reg)
    · by_cases ok : Relax.accept B t q A z=true
      · have inside : C5.parity z<A.size := by
          by_contra hn; simp [Relax.accept,Relax.eligible,hn] at ok
        have lim := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt inside)
        rw [Nat.succ_mul] at lim
        simp [ok,words,Slots.atIndex] at arr
        apply Finset.mem_union_right; apply Finset.mem_union_right
        simp [tableWords,words]; omega
      · simp [ok] at arr

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
