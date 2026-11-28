import LinftySVP.Layered.Proofs.C5.WidthsExplicitTail
import LinftySVP.Layered.Proofs.C5.WidthsExplicitKernels

/-! States of the rectangular LLL inside the install call. A state exists
only at the actual initial fuel or after the selected bad pair has taken a
swap. Its remaining recursive call has exactly the original return value. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open Impl.ReduceBasis
open private ColumnBound input_columns columnBound_mono reduced_columns gs_le_column initial_volume_bounds
  from LinftySVP.Layered.Proofs.C5.Cost
open private ArithmeticProof.initial_basis ArithmeticProof.change_combine ArithmeticProof.swap_col
  ArithmeticProof.swap_unit ArithmeticProof.reduceChange_basis ArithmeticProof.step_some
  from LinftySVP.Layered.Proofs.C5.Arithmetic
open private combine_unit from LinftySVP.Layered.Proofs.C5.Slide

inductive LLLVisit {m d} (B : Mat m d) : ℕ → Change d → Prop where
  | start : LLLVisit B (LLL.initialFuel B) 1
  | swap {f U i j} : LLLVisit B (f+1) U → badPair (reduceSuffix (applyChange B U) 0) = some (i,j) →
      LLLVisit B f (combine (LLL.updated (applyChange B U) U) (swapCols i j))

private theorem reduced_magnitude {m d b} (B : Mat m d) (rank : FullColRank B) (old : ColumnBound B b) :
    ColumnBound (reduceSuffix B 0) (b+d+1) :=
  reduced_columns _ (reduceSuffix_sizeReduced B 0 (by intros; omega)) b fun i =>
    (reduceSuffix_gs B 0 i) ▸ ((gs_le_column B rank i).trans (old i))

private theorem visit_magnitude {m d f U} {B : Mat m d} (rank : FullColRank B) (visit : LLLVisit B f U) :
    IsUnit U.det ∧ f ≤ LLL.initialFuel B ∧
    ColumnBound (applyChange B U) (2*width B+(LLL.initialFuel B-f)*(d+1)) := by
  induction visit with
  | start => simpa only [Nat.sub_self,Nat.zero_mul,Nat.add_zero,ArithmeticProof.initial_basis] using
      And.intro (by simp : IsUnit (1 : Change d).det) (And.intro le_rfl (input_columns B _ le_rfl))
  | @swap f V i j _ _ ih =>
    obtain ⟨unit,fuel,mag⟩ := ih
    have full := fullColRank_mul_intMatrix B rank V unit
    have red := reduced_magnitude _ full mag
    refine ⟨combine_unit (combine_unit unit (sizeReductionChange_isUnit _ 0)) (ArithmeticProof.swap_unit ..),
      by omega,?_⟩
    intro t
    rw [ArithmeticProof.change_combine,ArithmeticProof.swap_col]
    change FasterSVP.GDD26.norm (col (applyChange B (LLL.updated (applyChange B V) V)) _) ≤ _
    rw [show applyChange B (LLL.updated (applyChange B V) V) = reduceSuffix (applyChange B V) 0
      from ArithmeticProof.reduceChange_basis B V]
    have eq : LLL.initialFuel B-f = (LLL.initialFuel B-(f+1))+1 := by omega
    rw [eq,Nat.succ_mul (LLL.initialFuel B-(f+1)) (d+1)]
    simpa only [applyChange_eq,Nat.add_assoc] using red (Equiv.swap i j t)

theorem fuel_explicit {m d} (B : Mat m d) (rank : FullColRank B) :
    LLL.initialFuel B ≤ 4*(6*width B*d*d+2) := by
  obtain ⟨z,_,eq⟩ := lll_potential_integral B rank 1 (by simp)
  rw [ArithmeticProof.initial_basis] at eq
  have bound := (initial_volume_bounds B rank).2
  rw [eq] at bound
  have zle : z ≤ 2^(6*width B*d*d) := by exact_mod_cast bound
  have sz : z.size ≤ 6*width B*d*d+1 :=
    Nat.size_le.mpr (zle.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  unfold LLL.initialFuel
  rw [eq,Rat.num_natCast,Int.natAbs_natCast]
  omega

private theorem pass_height_bound {x k d w taken : ℕ} (hx : 2 ≤ x) (wd : w ≤ x^k)
    (steps : taken ≤ x^(k+12)) (hd : d ≤ x) : 2*w+taken*(d+1)+d+1 ≤ x^(k+20) := by c5_matrix_bound hx

theorem visit_powers {m d x k f U} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^k) (v : LLLVisit B f U) :
    let A := applyChange B U
    let V := LLL.updated A U
    width A ≤ x^(k+68) ∧ width (intMatrixRat U) ≤ x^(k+68) ∧
      width (reduceSuffix A 0) ≤ x^(k+68) ∧ width (intMatrixRat V) ≤ x^(k+68) := by
  obtain ⟨unit,_,mag⟩ := visit_magnitude rank v
  have red := reduced_magnitude _ (fullColRank_mul_intMatrix B rank U unit) mag
  have fuel : LLL.initialFuel B ≤ x^(k+12) := (fuel_explicit B rank).trans (by c5_matrix_bound hx)
  have left : LLL.initialFuel B-f ≤ x^(k+12) := (Nat.sub_le ..).trans fuel
  have bound : 2*width B+(LLL.initialFuel B-f)*(d+1)+d+1 ≤ x^(k+20) := pass_height_bound hx wb left hd
  have old := change_power hx B rank U hm hd wb (columnBound_mono mag (by
    exact (Nat.le_add_right _ d |>.trans (Nat.le_add_right _ 1) |>.trans bound)))
  let V := LLL.updated (applyChange B U) U
  have eq : applyChange B V = reduceSuffix (applyChange B U) 0 := ArithmeticProof.reduceChange_basis B U
  have next := change_power hx B rank V hm hd wb (eq ▸ columnBound_mono red bound)
  rw [eq] at next
  simpa only [Nat.max_eq_right (show k ≤ k+20 by omega),Nat.add_assoc] using
    And.intro old.1 (And.intro old.2 next)

theorem install_pass_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n)
    {f U} (visit : LLLVisit (installTail (Top.projectedBlock (rounds A j.val).out j)) f U) :
    let T := installTail (Top.projectedBlock (rounds A j.val).out j)
    let B := applyChange T U
    KernelWords a B 0 ∧ KernelWords a (reduceSuffix B 0) 0 ∧
      width (intMatrixRat U) ≤ stdWidth a ∧ width (intMatrixRat (LLL.updated B U)) ≤ stdWidth a := by
  let M := Top.projectedBlock (rounds A j.val).out j
  let T := installTail M
  have rank : FullColRank T := tail_rank M (projected_rank h j) (by omega)
  have hm := dimension a
  have hd : (a.n-j.val)-1 ≤ scale a := ((Nat.sub_le ..).trans (Nat.sub_le ..)).trans hm
  obtain ⟨w,u,c,t⟩ := visit_powers (two a) T rank hm hd (install_matrices h j).tail visit
  have r := fullColRank_mul_intMatrix T rank U (visit_magnitude rank visit).1
  have r' := fullColRank_mul_intMatrix _ r _ (sizeReductionChange_isUnit (applyChange T U) 0)
  exact ⟨kernel_of_power _ r hm hd w (by decide) 0,kernel_of_power _ r' hm hd c (by decide) 0,
    std u (by decide),std t (by decide)⟩

theorem install_kernels_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let M := Top.projectedBlock (rounds A j.val).out j
    KernelWords a (completed M) 1 ∧ KernelWords a (installTail M) 0 ∧
      KernelWords a (applyChange M (tidyChange M)) 0 := by
  let M := Top.projectedBlock (rounds A j.val).out j
  have r : FullColRank M := projected_rank h j
  have hm := dimension a
  have hd := (Nat.sub_le a.n j.val).trans hm
  have pos : 0 < a.n-j.val := by omega
  have sz := install_matrices h j
  exact ⟨kernel_of_power _ (completed_rank M r) hm hd sz.completed (by decide) 1,
    kernel_of_power _ (tail_rank M r pos) hm ((Nat.sub_le ..).trans hd) sz.tail (by decide) 0,
    kernel_of_power _ (tidy_rank M r pos) hm hd sz.tidy (by decide) 0⟩

end LinftySVP.Layered.Main.C5.Widths
