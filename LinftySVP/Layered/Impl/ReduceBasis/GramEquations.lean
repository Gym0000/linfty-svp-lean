import LinftySVP.Layered.Proofs.C5.Arithmetic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Preprocessing C5 FasterSVP.GDD26

/-- Projection after exactly the first k columns, also on rank-deficient
input. The dot product in every summand uses the unchanged input vector. -/
def projectedPrefix {m d} (B : Mat m d) (v : Point m) (k : ℕ) : Point m :=
  fun r => v r - ∑ i : Fin d, if i.val < k then component (rationalGS B i) v r else 0

@[simp] theorem projected_zero {m d} (B : Mat m d) (v : Point m) : projectedPrefix B v 0=v := by
  funext r; simp [projectedPrefix]

theorem projected_succ {m d} (B : Mat m d) (v : Point m) (i : Fin d) (r : Fin m) :
    projectedPrefix B v (i.val+1) r = projectedPrefix B v i.val r -
      ((v ⬝ᵥ rationalGS B i) / gsSq B i) * rationalGS B i r := by
  let term (j : Fin d) := component (rationalGS B j) v r
  have point (j : Fin d) : (if j.val < i.val+1 then term j else 0) =
      (if j.val < i.val then term j else 0) + (if j=i then term i else 0) := by
    by_cases e : j=i
    · subst j; simp
    · have ne : j.val≠i.val := fun eq => e (Fin.ext eq)
      have iff : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [e,iff]
  have sq : gsSq B i = rationalGS B i ⬝ᵥ rationalGS B i := by simp [gsSq,normSq,dotProduct,pow_two]
  change v r - (∑ j : Fin d, if j.val < i.val+1 then term j else 0) = _
  simp only [point,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [sq,dotProduct_comm v (rationalGS B i)]
  simp only [projectedPrefix,term,component,Pi.smul_apply,smul_eq_mul]
  ring

private theorem table_past {m d} (B : Mat m d) (i : Fin d) (k : ℕ) (hi : i.val < k) :
    gsTable B k i=gsTable B (i.val+1) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : i.val=k
    · rw [eq]
    · have lt : i.val < k := by omega
      by_cases hk : k < d
      · have ne : i≠(⟨k,hk⟩ : Fin d) := fun e => eq (congrArg Fin.val e)
        simpa only [gsTable,dif_pos hk,Function.update_of_ne ne] using ih lt
      · simpa only [gsTable,dif_neg hk] using ih lt

theorem projected_column {m d} (B : Mat m d) (j : Fin d) :
    projectedPrefix B (col B j) j.val = rationalGS B j := by
  have last : rationalGS B j=gsTable B (j.val+1) j := by
    exact (congrFun (rationalGS_eq_table B) j).trans (table_past B j d j.isLt)
  rw [last,gsTable,dif_pos j.isLt,Function.update_self]
  have cut : Finset.Iio j=Finset.univ.filter (fun i : Fin d => i.val < j.val) := by ext i; simp only [Finset.mem_Iio, Finset.mem_filter,Finset.mem_univ,true_and]; rfl
  funext r; simp only [projectedPrefix,Pi.sub_apply,Finset.sum_apply,cut,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with lt
  · have past : rationalGS B i=gsTable B j.val i := by
      exact ((congrFun (rationalGS_eq_table B) i).trans (table_past B i d i.isLt)).trans (table_past B i j.val lt).symm
    rw [past]
  · rfl

theorem projected_block {m d} (B : Mat m d) (start len : ℕ) (j : Fin len) (hj : start+j.val < d) :
    col (C5.block B start len) j=projectedPrefix B (col B ⟨_,hj⟩) start := by
  funext r; simp [C5.block,col,projectedPrefix,hj]

theorem norm_dot {m d} (B : Mat m d) (j : Fin d) :
    rationalGS B j ⬝ᵥ rationalGS B j=gsSq B j := by simp [dotProduct,gsSq,normSq,pow_two]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
