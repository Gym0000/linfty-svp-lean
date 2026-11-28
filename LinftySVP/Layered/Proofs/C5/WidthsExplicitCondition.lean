import LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL

/-! The initial LLL and the committed prefix bases used by exactMV. Each
prefix is re-estimated from the original block and its number of columns. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open Impl.ReduceBasis
open private conditionAt_columns conditionAt_unit ColumnBound columnBound_mono lll_same_gs
  input_columns reduced_columns from LinftySVP.Layered.Proofs.C5.Cost
open private fold_out_eq from LinftySVP.Layered.Proofs.C5.Slide
open private ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

private theorem prefix_bound {m d} (B : Mat m d) (rank : FullColRank B) (t : ℕ) :
    let U := (conditionPrefix B t).out
    IsUnit U.det ∧ ColumnBound (applyChange B U) (2*width B+d+d+1+d*(2*d+1)) := by
  let burn := 2*d+1
  let step := fun (V : Change d) (i : ℕ) => (conditionAt B V (i+1)).out
  have loop (L : List ℕ) (indices : ∀ i ∈ L, i < d) (U : Change d) (unit : IsUnit U.det)
      (b : ℕ) (mag : ColumnBound (applyChange B U) b) :
      IsUnit (L.foldl step U).det ∧ ColumnBound (applyChange B (L.foldl step U)) (b+L.length*burn) := by
    induction L generalizing U b with
    | nil => simpa only [List.foldl_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] using And.intro unit mag
    | cons i L ih =>
      have valid := indices i List.mem_cons_self
      have rest := ih (fun q h => indices q (List.mem_cons_of_mem i h)) (step U i)
        (conditionAt_unit B rank unit valid) (b+burn) (conditionAt_columns B rank unit valid mag)
      simpa only [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm burn] using rest
  have heights := lll_same_gs B rank 1 (by simp) _ (input_columns B _ le_rfl)
  rw [ArithmeticProof.initial_basis] at heights
  let L := (List.range d).reverse.take t
  have final := loop L (fun i h => List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take h)))
    _ (lll_unit B) _ (reduced_columns _ (lll_stops B rank).2 _ heights)
  have len : L.length ≤ d := by simp [L]
  dsimp only [conditionPrefix,Bind.bind]
  rw [fold_out_eq]
  exact ⟨final.1,columnBound_mono final.2 (Nat.add_le_add_left (Nat.mul_le_mul_right burn len) _)⟩

theorem prefix_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (w : width B ≤ x^k) (t : ℕ) :
    let U := (conditionPrefix B t).out
    IsUnit U.det ∧ width (applyChange B U) ≤ x^(k+60) ∧ width (intMatrixRat U) ≤ x^(k+60) := by
  obtain ⟨u,mag⟩ := prefix_bound B rank t
  have high : 2*width B+d+d+1+d*(2*d+1) ≤ x^(k+12) := by c5_matrix_bound hx
  have c := change_power hx B rank _ hm hd w (columnBound_mono mag high)
  exact ⟨u,by simpa only [Nat.max_eq_right (show k≤k+12 by omega),Nat.add_assoc] using c⟩

end LinftySVP.Layered.Main.C5.Widths
