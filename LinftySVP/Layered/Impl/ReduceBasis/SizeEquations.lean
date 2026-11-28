import LinftySVP.Layered.Proofs.C5.Arithmetic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open C5 Preprocessing FasterSVP.GDD26

def remainder {m d} (B : Mat m d) (k : ℕ) (le : k≤d) (v : Point m) : Point m :=
  v-B.mulVec (fun i => (reductionCoefficients B k le v i : ℚ))

def recorded {m d} (B : Mat m d) (k : ℕ) (le : k≤d) (v : Point m)
    (old : Fin d → Option ℚ) (i : Fin d) :=
  if i.val < k then some ((reductionCoefficients B k le v i : ℤ) : ℚ) else old i

@[simp] theorem remainder_zero {m d} (B : Mat m d) (h : 0≤d) (v : Point m) : remainder B 0 h v=v := by
  funext i; simp [remainder,reductionCoefficients,Matrix.mulVec,dotProduct]
@[simp] theorem recorded_zero {m d} (B : Mat m d) (h : 0≤d) (v : Point m) (old) : recorded B 0 h v old=old := by
  funext i; simp [recorded]

theorem remainder_step {m d} (B : Mat m d) (j : Fin d) (v : Point m) :
    let a := roundingCoefficient B v j
    let v' := v-(a : ℚ) • col B j
    remainder B (j.val+1) j.isLt v=remainder B j.val j.isLt.le v' := by
  intro a v'
  let z := reductionCoefficients B j.val j.isLt.le v'
  have defn : reductionCoefficients B (j.val+1) j.isLt v=z+Pi.single j a := rfl
  have cast : (fun i : Fin d => (((z+Pi.single j a : Fin d → ℤ) i : ℤ) : ℚ)) = (fun i => (z i : ℚ))+Pi.single j (a : ℚ) := by
    funext i; by_cases e : i=j <;> simp [e]
  simp only [remainder,defn,cast,Matrix.mulVec_add,Matrix.mulVec_single]
  have scaled : (fun i => B i j*(a : ℚ))=(a : ℚ) • col B j := by funext i; simp [col,mul_comm]
  change v-(B.mulVec (fun i => (z i : ℚ))+(fun i => B i j*(a : ℚ)))=v'-B.mulVec (fun i => (z i : ℚ))
  rw [scaled]; dsimp only [v']; abel

theorem recorded_step {m d} (B : Mat m d) (j : Fin d) (v : Point m) (old : Fin d → Option ℚ) :
    let a := roundingCoefficient B v j
    let v' := v-(a : ℚ) • col B j
    recorded B (j.val+1) j.isLt v old =
      recorded B j.val j.isLt.le v' (Function.update old j (some (a : ℚ))) := by
  intro a v'
  let z := reductionCoefficients B j.val j.isLt.le v'
  have defn : reductionCoefficients B (j.val+1) j.isLt v=z+Pi.single j a := rfl
  have zero : z j=0 := (reductionCoefficients_spec B j.val j.isLt.le v').1 j le_rfl
  funext i
  by_cases e : i=j
  · subst i; simp [recorded,defn,zero]
  · have neq : i.val≠j.val := fun h => e (Fin.ext h)
    have iff : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp only [recorded,iff,defn,Function.update_of_ne e,Pi.add_apply,Pi.single_eq_of_ne e,add_zero]
    rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
