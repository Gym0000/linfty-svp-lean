import LinftySVP.Layered.Impl.ReduceBasis.Kern4Visit
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 SlideMemory Preprocessing FasterSVP.GDD26
open private Kern4.change_entries from LinftySVP.Layered.Impl.ReduceBasis.Kern4Visit

/-- Dot-product workspace for a single size pass or a triangular dual pass. -/
def passWords (m d s : ℕ) := 20485*(m+d+2)^3*(s+2)

theorem passRoom {m d s W X : ℕ} (one : 1 ≤ W) (bound : W ≤ 4096*(m+d+2)^2*(s+2))
    (wide : passWords m d s ≤ X) : Kern.Widths m W X ∧ 1+d*(2*W+1) ≤ X := by
  let x := m+d+2
  have pos : 1 ≤ x^2*(s+2) := Nat.mul_pos (pow_pos (by dsimp [x]; omega) _) (by omega)
  have room : 5*x*(W+1) ≤ X := calc
    _ ≤ 5*x*(4096*x^2*(s+2)+x^2*(s+2)) := Nat.mul_le_mul_left _ (Nat.add_le_add bound pos)
    _ = passWords m d s := by change _=20485*x^3*(s+2); ring
    _ ≤ X := wide
  refine ⟨(gramRoom one ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (show m+1 ≤ x by dsimp [x]; omega))).trans room)).1,
    le_trans ?_ room⟩
  dsimp only [x]
  ring_nf
  omega

/-- The compact tidy caller chooses the size-pass and transform operand
widths. The two matrix products and the actual measured fee are explicit. -/
structure TidyWidths₂ {m d} (B : Mat m d) (U : Change d) (X W V : ℕ) : Prop where
  applyDot : 1+d*(2*(width B+width (intMatrixRat U))+1) ≤ X
  sizePass : Kern.Widths m W X
  sizeOperands : Kern.SizeWidth (applyChange B U) 0 W
  transform : ∀ i j, Rational.Width (U i j : ℚ) V ∧ Rational.Width (sizeReductionChange (applyChange B U) 0 i j : ℚ) V
  transformDot : 1+d*(2*V+1) ≤ X
  total : SlideTidy.costArg B U ≤ X
  fee : (arithmeticFee (SlideTidy.costArg B U)).size ≤ X

private theorem fee_bits (t : ℕ) : (arithmeticFee t).size ≤ 7+8*(t+2) := by
  have cap : arithmeticFee t < 2^(7+8*(t+2)) := by
    rw [pow_add,Nat.mul_comm 8 (t+2),pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide : 64 < 2^7)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8) (by positivity)
  exact Nat.size_le.mpr cap

/-- Both dot products, all descending corrections and every repeated square
in the fee fit a cubic dimension bound linear in the measured tidy argument. -/
theorem tidyWidths₂_linear {m d X} (B : Mat m d) (U : Change d) (rank : FullColRank (applyChange B U))
    (wide : passWords m d (SlideTidy.costArg B U) ≤ X) :
    let A := applyChange B U
    let t := SlideTidy.costArg B U
    TidyWidths₂ B U X (sizeData A) (max t (sizeData A)) := by
  intro A t
  let lim := 4096*(m+d+2)^2*(t+2)
  have st : width A ≤ t := by dsimp [A,t,SlideTidy.costArg]; omega
  have u : width (intMatrixRat U) ≤ t := by dsimp [t,SlideTidy.costArg]; omega
  have b : width B + width (intMatrixRat U) ≤ t := by dsimp [t,SlideTidy.costArg]; omega
  have tl : t ≤ lim := by dsimp only [lim]; ring_nf; omega
  have sl : sizeData A ≤ lim := (sizeData_linear A).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right st 2))
  have one : 1 ≤ sizeData A := by unfold sizeData; omega
  have sw := sizeOperands_linearData A rank 0
  have big := passRoom (one.trans (le_max_right t _)) (max_le tl sl) wide
  refine ⟨le_trans ?_ big.2,(passRoom one sl wide).1,sw,?_,big.2,(le_max_left ..).trans big.1.le,?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (b.trans (le_max_left ..))) 1)) 1
  · intro i j
    exact ⟨C5.Widths.entry_of_width (intMatrixRat U) (u.trans (le_max_left ..)) i j,
      width_mono (Kern4.change_entries A sw one i j) (le_max_right ..)⟩
  · apply (fee_bits t).trans (le_trans _ wide)
    unfold passWords
    change 7+8*(t+2) ≤ 20485*(m+d+2)^3*(t+2)
    ring_nf
    omega

theorem tidySafe₂ (w : Window) {m d W V} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257 < p)
    (hd : 0 < d) (lim : LLL.limit p m d ≤ w.hi) (mh : m ≤ w.hi)
    (D : TidyWidths₂ B U (w.env 0).width W V) : TidySafe w p hp B U := by
  let A := applyChange B U
  have cap := D.total
  dsimp only [SlideTidy.costArg] at cap
  exact Kern2.tidySafe w hp B U hd lim (by have := D.sizePass.rnd; omega) mh
    (C5.Widths.entry_of_width B (by omega)) (C5.Widths.entry_of_width A (by dsimp only [A]; omega))
    (C5.Widths.entry_of_width (intMatrixRat U) (by omega))
    (C5.Widths.entry_of_width (intMatrixRat (LLL.updated A U)) (by dsimp only [A]; omega))
    (C5.Widths.entry_of_width B (Nat.le_add_right ..)) (C5.Widths.entry_of_width (intMatrixRat U) (Nat.le_add_left ..))
    D.applyDot D.sizePass D.sizeOperands (fun i j => (D.transform i j).1) (fun i j => (D.transform i j).2) D.transformDot
    (bits_nat ((Nat.size_le.mpr Nat.lt_two_pow_self).trans D.total)) (bits_nat D.fee)

theorem tidyRegsP₂ (w : Window) {m d W V} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257 < p)
    (rank : FullColRank B) (unit : IsUnit U.det) (hd : 0 < d) (lim : LLL.limit p m d ≤ w.hi) (mh : m ≤ w.hi)
    (D : TidyWidths₂ B U (w.env 0).width W V) :
    let r := C5.tidy B U
    Top.PRule w SlideTidy.code (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 r.localOps,reg 217 r.peak,change (LLL.uBase p m d) r.out] (SlideTidy.tidyFee B U) := by
  intro r
  have safe := tidySafe₂ w B U p hp hd lim mh D
  have dense := Kern2.tidyP w B U p hp (SlideTidy.arrayPaid hp B U rank unit (fun _ => none)) safe
  apply Kern2.paidP (SlideMemory.tidyRegsPaid B U p hp rank unit)
  intro u entry
  have src := SlideArray.tidy hp B U u ((scalar_holds ..).mp entry.1) ((scalar_holds ..).mp entry.2.1)
    ((scalar_holds ..).mp entry.2.2.1) (SlideWire.toPairs _ _ _ entry.2.2.2.1)
    (fun i k => SlideWire.toPairs (SlideWire.changeGrid U) _ _ entry.2.2.2.2.1 k i)
  obtain ⟨v,k,st,_⟩ := dense u src
  exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
