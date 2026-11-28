import LinftySVP.Layered.Impl.ReduceBasis.Kern4Widths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageGramWidths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLVisit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open FasterSVP.GDD26.A4Math
open SlideGramSize (Common)
open private SlideSizeBounds.gram_mono from LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2
open private C5.Widths.visit_magnitude C5.Widths.reduced_magnitude from LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL
open private C5.matrix_entries_width C5.col_entry_abs C5.ColumnBound C5.columnBound_mono from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.reduceChange_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

/-- Dimension degree one suffices for every Gram quantity, including partial residuals. -/
theorem gramData_linear {m d} (B : Mat m d) :
    ShortPage.gramData B ≤ 512*(m+d+2)*(width B+2) := by
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (show m+d ≤ width B by unfold C5.width; omega)
  unfold ShortPage.gramData ShortPage.gramResidual SlideGramSize.inverseWidth SlideVolume.volumeWidth
  rw [eq]
  ring_nf
  omega

/-- A single comparison pays all arithmetic in the Gram table as well as a cache scan. -/
theorem gramRoom {m W X : ℕ} (one : 1 ≤ W) (room : 5*(m+1)*(W+1) ≤ X) :
    Widths m W X ∧ 5*W+5 ≤ X := by
  ring_nf at room
  refine ⟨⟨one,?_,?_,?_,?_⟩,?_⟩ <;> (try ring_nf) <;> omega

theorem initial_gram_linear {m d X} (B : Mat m d) (rank : FullColRank B)
    (room : 2565*(m+d+2)^2*(width B+2) ≤ X) :
    GramWidth B (ShortPage.gramData B) ∧ Widths m (ShortPage.gramData B) X := by
  have room' : 5*(m+1)*(ShortPage.gramData B+1) ≤ X := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (gramData_linear B) 1))
    apply le_trans _ room
    ring_nf
    omega
  exact ⟨ShortPage.gram_operands B rank,(gramRoom (by unfold ShortPage.gramData; omega) room').1⟩

/-- All columns of an integral change are in the original rational lattice.
One denominator therefore covers all entries even after many swaps. -/
private theorem changed_encoding {m d h} (B : Mat m d) (U : Change d)
    (mag : C5.ColumnBound (applyChange B U) h) :
    width (applyChange B U) ≤
      2*(m+d+2)+1+2*(2*(m+d+2)+1)+(m+d+2)^2*(6*(width B+h)+3) := by
  let C := applyChange B U
  have common := C5.Widths.lattice_common B C (fun j => lattice_mul_intMatrix_subset B U (col_mem_lattice C j))
    (fun i j => (C5.col_entry_abs C i j).trans (mag j))
  simpa only [pow_two] using C5.matrix_entries_width (s := m+d+2) (by omega) C (by omega) common.entry

/-- Encodings before and after the size pass, at every physical visit (also at fuel zero). -/
theorem visit_basis_linear {m d f A U ops pk} {B : Mat m d} (v : Visit B f A U ops pk) (rank : FullColRank B) :
    let x := m+d+2
    let cap := 256*x^5*(width B+2)
    FullColRank A ∧ FullColRank (reduceSuffix A 0) ∧ width A+2 ≤ cap ∧ width (reduceSuffix A 0)+2 ≤ cap := by
  intro x cap
  obtain ⟨rfl,visit,_⟩ := ShortPage.physical_visit v
  obtain ⟨unit,_,mag⟩ := C5.Widths.visit_magnitude rank visit
  have full := fullColRank_mul_intMatrix B rank U unit
  let V := LLL.updated (applyChange B U) U
  have eq : applyChange B V = reduceSuffix (applyChange B U) 0 := C5.ArithmeticProof.reduceChange_basis B U
  have hA := changed_encoding B U (C5.columnBound_mono (b := 2*width B+(LLL.initialFuel B-f)*(d+1)+d+1) mag (by omega))
  have hC := changed_encoding B V (eq ▸ (C5.Widths.reduced_magnitude _ full mag))
  rw [eq] at hC
  let s := width B
  have fuel := (Nat.sub_le (LLL.initialFuel B) f).trans (C5.Widths.fuel_explicit B rank)
  have top : 2*s+(LLL.initialFuel B-f)*(d+1)+d+1 ≤ 2*s+(4*(6*s*d*d+2))*(d+1)+d+1 := by gcongr
  have bound : 2*x+1+2*(2*x+1)+x^2*(6*(s+(2*s+(4*(6*s*d*d+2))*(d+1)+d+1))+3)+2 ≤ cap := by
    dsimp only [cap,x,s]
    ring_nf
    omega
  have height : 2*x+1+2*(2*x+1)+x^2*(6*(s+(2*s+(LLL.initialFuel B-f)*(d+1)+d+1))+3)+2 ≤ cap :=
    le_trans (by gcongr) bound
  refine ⟨full,fullColRank_mul_intMatrix _ full _ (sizeReductionChange_isUnit _ 0),?_,?_⟩
  · exact (Nat.add_le_add_right hA 2).trans height
  · exact (Nat.add_le_add_right hC 2).trans height

/-- The Gram and actual adjacent-pair Lovász operands on the reduced matrix
have dimension degree six and input-width degree one. -/
theorem visit_gram_linear {m d f A U ops pk} {B : Mat m d} (v : Visit B f A U ops pk) (rank : FullColRank B) :
    let C := reduceSuffix A 0
    let cap := 131072*(m+d+2)^6*(width B+2)
    GramWidth C cap ∧ ShortPage.gramData C ≤ cap ∧ 5*lovaszWidth C+5 ≤ 5*cap+5 := by
  intro C cap
  obtain ⟨_,full,_,size⟩ := visit_basis_linear v rank
  have bound : ShortPage.gramData C ≤ cap := calc
    _ ≤ 512*(m+d+2)*(width C+2) := gramData_linear C
    _ ≤ 512*(m+d+2)*(256*(m+d+2)^5*(width B+2)) := Nat.mul_le_mul_left _ size
    _ = cap := by unfold cap; ring
  have gram := ShortPage.gram_operands C full
  exact ⟨SlideSizeBounds.gram_mono gram bound,bound,by have := (lovaszWidth_le gram).trans bound; omega⟩

/-- One comparison with the caller's word allowance discharges the entire cache rule. -/
theorem visit_choose_linear {m d f A U ops pk X} {B : Mat m d} (v : Visit B f A U ops pk) (rank : FullColRank B)
    (room : 655365*(m+d+2)^7*(width B+2) ≤ X) : ChooseWidths₂ X (ShortPage.gramData (reduceSuffix A 0)) A := by
  let C := reduceSuffix A 0
  obtain ⟨_,full,_,_⟩ := visit_basis_linear v rank
  obtain ⟨_,bound,_⟩ := visit_gram_linear v rank
  have fit : 5*(m+1)*(ShortPage.gramData C+1) ≤ X := calc
    _ ≤ 5*(m+d+2)*(131072*(m+d+2)^6*(width B+2)+1) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega)) (Nat.add_le_add_right bound 1)
    _ ≤ 655365*(m+d+2)^7*(width B+2) := by
      let x := m+d+2
      change 5*x*(131072*x^6*(width B+2)+1) ≤ 655365*x^7*(width B+2)
      have hx : x ≤ x^7 := Nat.le_self_pow (by decide) x
      ring_nf
      omega
    _ ≤ X := room
  have gram := ShortPage.gram_operands C full
  obtain ⟨wd,cmp⟩ := gramRoom (by unfold ShortPage.gramData; omega) fit
  exact ⟨gram,wd,by have := lovaszWidth_le gram; change 5*lovaszWidth C+5 ≤ X; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
