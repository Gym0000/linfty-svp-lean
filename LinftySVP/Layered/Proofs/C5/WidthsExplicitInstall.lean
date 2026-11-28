import LinftySVP.Layered.Proofs.C5.WidthsExplicitSelect

/-! The installed transform is recovered from the size-reduced output and
the left inverse of the projected basis. The same estimate works for the
integer transform carried through a rectangular LLL pass. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open Impl.ReduceBasis SlideGramSize
open private leftCoordinates coordinates_left ColumnBound col_entry_abs columnBound_mono input_columns
  reduced_columns install_gs matrix_entries_width single_encoding from LinftySVP.Layered.Proofs.C5.Cost
open private install_out tidy_out change_combine from LinftySVP.Layered.Proofs.C5.Slide

theorem change_power {m d x i j} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B) (U : Change d)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^i) (mag : ColumnBound (applyChange B U) (x^j)) :
    width (applyChange B U) ≤ x^(max i j+48) ∧ width (intMatrixRat U) ≤ x^(max i j+48) := by
  let Y := applyChange B U
  have y := lattice_common B Y (fun c => lattice_mul_intMatrix_subset B U (col_mem_lattice Y c))
    (fun r c => (col_entry_abs Y r c).trans (mag c))
  have restore : leftCoordinates B * Y = intMatrixRat U := by
    change leftCoordinates B * (B*intMatrixRat U) = _
    rw [← Matrix.mul_assoc,coordinates_left B rank,Matrix.one_mul]
  have u := (coordinates_common hx B hm hd wb).mul y
  rw [restore] at u
  constructor
  · exact common_width (k := max i j+32) hx y hm hd (by c5_matrix_bound hx)
  · exact common_width (k := max i j+32) hx u hd hd (by c5_matrix_bound hx)

theorem install_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (pos : 0 < d) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^k) :
    let U := (install B (selectCoeff B).out).out
    width (applyChange B U) ≤ x^(k+60) ∧ width (intMatrixRat U) ≤ x^(k+60) := by
  let z := (selectCoeff B).out
  let U := (install B z).out
  let b := d+1+2*width B
  have cols : ColumnBound B b := columnBound_mono (input_columns B _ le_rfl) (by dsimp only [b]; omega)
  have heights := install_gs B rank pos b cols z (selected_bound B pos rank).1 (selected_radius B pos rank)
  have reduced : SizeReduced (applyChange B U) := by
    dsimp only [U]
    rw [install_out,tidy_out,change_combine]
    exact reduceSuffix_sizeReduced _ 0 (by intros; omega)
  have mag := reduced_columns _ reduced _ heights
  have bound : b+d+d+1 ≤ x^(k+12) := by dsimp only [b]; c5_matrix_bound hx
  have out := change_power hx B rank U hm hd wb (columnBound_mono mag bound)
  simpa only [Nat.max_eq_right (show k ≤ k+12 by omega),Nat.add_assoc] using out

theorem embed_power {d r x k} (hx : 2 ≤ x) (p : ℕ) (U : Change r) (hd : d ≤ x)
    (wu : width (intMatrixRat U) ≤ x^k) :
    width (intMatrixRat (embed (d := d) p U)) ≤ x^(k+18) := by
  apply (matrix_entries_width (b := x^k+10) hd _ hd ?_).trans
  · c5_matrix_bound hx
  · intro i j
    change (encRat ((embed p U i j : ℤ) : ℚ)).length ≤ _
    unfold embed
    split
    · rename_i e
      exact (single_encoding (intMatrixRat U) ⟨_,e.2.1⟩ ⟨_,e.2.2.2⟩).trans (by unfold width at wu; omega)
    · split <;> norm_num [Encoding.encRat_length]

theorem installed_power {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let B := (rounds A j.val).out
    let U := Top.chosenChange B j
    width (applyChange (Top.projectedBlock B j) U) ≤ (scale a)^522 ∧
      width (intMatrixRat U) ≤ (scale a)^522 :=
  install_power (two a) _ (projected_rank h j) (by omega) (dimension a)
    ((Nat.sub_le ..).trans (dimension a)) (projected_power h j)

theorem install_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let M := Top.projectedBlock (rounds A j.val).out j
    let U := (install M (selectCoeff M).out).out
    width (intMatrixRat U) ≤ stdWidth a ∧ width (applyChange M U) ≤ stdWidth a :=
  ⟨std (installed_power h j).2 (by decide),std (installed_power h j).1 (by decide)⟩

theorem embedded_power {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    width (intMatrixRat (embed (d := a.n) j.val (Top.chosenChange (rounds A j.val).out j))) ≤ (scale a)^540 :=
  embed_power (two a) _ _ (dimension a) (installed_power h j).2

theorem embed_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    width (intMatrixRat (embed (d := a.n) j.val (Top.chosenChange (rounds A j.val).out j))) ≤ stdWidth a :=
  std (embedded_power h j) (by decide)

theorem lifted_power {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    width (Top.lifted (rounds A j.val).out j) ≤ (scale a)^564 := by
  have p := product_power (i := 414) (j := 540) (two a) _ _ (dimension a) (dimension a) (dimension a)
    (round_power h _ j.isLt.le) (embedded_power h j)
  rw [show max 414 540+24 = 564 by decide] at p
  exact p

theorem lifted_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    width (Top.lifted (rounds A j.val).out j) ≤ stdWidth a :=
  std (lifted_power h j) (by decide)

theorem apply_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let B := (rounds A j.val).out
    width (applyChange B (embed j.val (Top.chosenChange B j))) ≤ stdWidth a :=
  lifted_width_std h j

end LinftySVP.Layered.Main.C5.Widths
