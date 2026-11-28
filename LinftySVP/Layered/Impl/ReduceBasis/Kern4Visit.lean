import LinftySVP.Layered.Impl.ReduceBasis.Kern4Ledger
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Size

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open SlideGramSize (Common)
open private C5.leftCoordinates C5.coordinates_left from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.reduceChange_basis from LinftySVP.Layered.Proofs.C5.Arithmetic
open private SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

/-- Rational encoding bound for entries of the change taking B to A. -/
def coordinateData {m d} (B A : Mat m d) :=
  6*(SlideGramSize.inverseWidth d (width B+width B+m)+width B+d+width A+m)+3

private theorem coordinate_entries {m d} (B A : Mat m d) (U : Change d) (rank : FullColRank B)
    (eq : A=applyChange B U) : ∀ i j, Rational.Width (U i j : ℚ) (coordinateData B A) := by
  have b := Common.input B
  have cur := (((b.transpose.mul b).inv.mul b.transpose).mul (Common.input A))
  have restore : intMatrixRat U = C5.leftCoordinates B*A := by
    rw [eq,C5.applyChange_eq,←Matrix.mul_assoc,C5.coordinates_left B rank,Matrix.one_mul]
  intro i j
  change Rational.Width (intMatrixRat U i j) _
  rw [restore]
  exact SlideGramSize.ofLength _ (cur.entry i j)

private theorem change_entries {m d W} (A : Mat m d) (sw : SizeWidth A 0 W) (one : 1 ≤ W) (i j : Fin d) :
    Rational.Width (sizeReductionChange A 0 i j : ℚ) W := by
  by_cases eq : i=j
  · subst i
    have z := suffixCorrections_supported A 0 j j le_rfl
    have e : sizeReductionChange A 0 j j=1 := by simp [sizeReductionChange,z]
    rw [e,Int.cast_one]
    exact ⟨one,one⟩
  · have e : sizeReductionChange A 0 i j= -suffixCorrections A 0 j i := by simp [sizeReductionChange,Matrix.one_apply,eq]
    rw [e]
    refine ⟨?_,?_⟩
    · rw [Rat.num_intCast]
      change (-(suffixCorrections A 0 j i)).natAbs.size ≤ W
      rw [Int.natAbs_neg]
      exact sw.corr j i
    · rw [Rat.den_intCast]
      exact one

/-- One word allowance for the full LLL kernel including size reduction,
both change matrices, control, the actual fee and the peak registers. -/
def kernelWords (m d s : ℕ) := 8388608*(m+d+2)^8*(s+2)

private theorem visit_room {m d s W : ℕ} (bound : W ≤ 1048576*(m+d+2)^7*(s+2)) :
    5*(m+1)*(W+1) ≤ kernelWords m d s ∧ 1+d*(2*W+1) ≤ kernelWords m d s := by
  let x := m+d+2
  have pos : 1 ≤ x^7*(s+2) := by
    exact Nat.mul_pos (pow_pos (by (dsimp [x]; omega)) _) (by omega)
  have wide : W+1 ≤ 1048577*x^7*(s+2) := calc
    _ ≤ 1048576*x^7*(s+2)+x^7*(s+2) := Nat.add_le_add bound pos
    _ = _ := by ring
  have hi : 5*x*(W+1) ≤ kernelWords m d s := calc
    _ ≤ 5*x*(1048577*x^7*(s+2)) := Nat.mul_le_mul_left _ wide
    _ ≤ 8388608*x^8*(s+2) := by ring_nf; omega
  constructor
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (show m+1 ≤ x by dsimp [x]; omega))).trans hi
  · apply le_trans _ hi
    dsimp only [x]
    ring_nf
    omega

private theorem coordinate_cap {m d} (B A : Mat m d)
    (size : width A+2 ≤ 256*(m+d+2)^5*(width B+2)) :
    coordinateData B A ≤ 1048576*(m+d+2)^7*(width B+2) := by
  unfold coordinateData SlideGramSize.inverseWidth
  ring_nf at size ⊢
  omega

/-- All twelve fields of the physical positive-fuel visit use widths linear
in the encoded input, including every descending update of the size pass. -/
theorem visitWidths_linear {m d f A U ops pk X} {B : Mat m d} (v : Visit B (f+1) A U ops pk)
    (rank : FullColRank B) (wide : kernelWords m d (width B) ≤ X) :
    VisitWidths X (sizeData A) (max (coordinateData B A) (sizeData A)) B A U ops pk := by
  let C := reduceSuffix A 0
  let V := LLL.updated A U
  let s := width B
  let x := m+d+2
  let cap := 1048576*x^7*(s+2)
  obtain ⟨full,_,wa,wc⟩ := visit_basis_linear v rank
  have sw := sizeOperands_linearData A full 0
  have fit : sizeData A ≤ cap := calc
    _ ≤ 4096*x^2*(width A+2) := sizeData_linear A
    _ ≤ 4096*x^2*(256*x^5*(s+2)) := Nat.mul_le_mul_left _ wa
    _ = _ := by dsimp only [cap]; ring
  have wd := (gramRoom (show 1 ≤ sizeData A by unfold sizeData; omega) ((visit_room fit).1.trans wide)).1
  have bd := (visit_room (max_le (coordinate_cap B A wa) fit)).2.trans wide
  have eq := (ShortPage.physical_visit v).1
  have target : C=applyChange B V := by
    dsimp only [C,V]; rw [eq]
    exact (C5.ArithmeticProof.reduceChange_basis B U).symm
  have cFit := (visit_room (coordinate_cap B C wc)).1.trans wide
  have cW : coordinateData B C ≤ X := by
    have := Nat.le_mul_of_pos_left (coordinateData B C+1) (by positivity : 0 < 5*(m+1))
    omega
  let n := LLL.chargeWidth B A C V
  obtain ⟨charge,peak⟩ := ShortPage.visit_debit v
  change ops+arithmeticFee n ≤ (lll B).localOps at charge
  change max pk n ≤ (lll B).peak at peak
  have loc : (lll B).localOps ≤ (lll B).work := Nat.le_add_right ..
  have pkWork := Top.FillPeak.lllGood B
  have word : ((lll B).work+1).size ≤ X := by
    apply (workWord_linear B rank).trans (le_trans _ wide)
    unfold kernelWords
    ring_nf
    omega
  have bit {i : ℕ} (le : i ≤ (lll B).work+1) : i.size ≤ X := (Nat.size_le_size le).trans word
  have wp : pk.size ≤ X := bit (by change (lll B).peak ≤ (lll B).work at pkWork; omega)
  have wn : n.size ≤ X := bit (by change (lll B).peak ≤ (lll B).work at pkWork; omega)
  refine ⟨fun i j => width_mono (sw.gram.basis i j) wd.le,fun i j => width_mono (sw.output i j) wd.le,
    fun i j => width_mono ((coordinate_entries B C V rank target) i j) cW,bits_nat wn,wd,sw,
    fun i j => width_mono ((coordinate_entries B A U rank eq) i j) (le_max_left ..),
    fun i j => width_mono (change_entries A sw wd.one i j) (le_max_right ..),bd,
    bits_nat (bit (by change ops+1+arithmeticFee n ≤ _; omega)),bits_nat wp,?_⟩
  change bits ((n:ℤ)-pk) ≤ X
  by_cases h : n ≤ pk
  · exact bits_neg_le (T := pk) (abs_le.mpr ⟨by omega,by omega⟩) wp
  · exact bits_neg_le (T := n) (abs_le.mpr ⟨by omega,by omega⟩) wn

/-- The complete visit contract needs one comparison with the caller's window. -/
theorem visitBounds₂_linear {m d X} (B : Mat m d) (rank : FullColRank B) (wide : kernelWords m d (width B) ≤ X) :
    VisitBounds₂ X B := by
  intro n A U ops pk v
  have choose : 655365*(m+d+2)^7*(width B+2) ≤ X := by
    apply le_trans _ wide
    unfold kernelWords
    ring_nf
    omega
  exact ⟨⟨_,visit_choose_linear v rank choose⟩,_,_,visitWidths_linear v rank wide⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
