import LinftySVP.Layered.Impl.Grid.Domain
import LinftySVP.Layered.Impl.Grid.MeshLcm
import LinftySVP.Layered.Impl.Grid.Initial

namespace LinftySVP.Layered.Main.Impl.Grid.MeshRange
open Algorithm Structured Model Kit

def seed {n} (B : RationalBasis n) (p : ℕ) (ell : ℚ) :=
  6*p*(Mesh.colsDen (entries B) 1)*ell.den*n^10

theorem seed_product {n} (A : RationalBasis n) (p : ℕ) (ell : ℚ) :
    seed A p ell * Mesh.widthProduct (Mesh.firstNum n ell) (Mesh.firstDen n ell) (computedDepth n+1) =
      Mesh.denominator A p ell := by unfold seed Mesh.denominator; ring

theorem widthProduct_pos (U V : ℕ) (hV : 0 < V) (t : ℕ) :
    0 < Mesh.widthProduct U V t := by
  induction t generalizing U V with
  | zero => exact Nat.one_pos
  | succ t ih =>
    exact Nat.mul_pos (Nat.div_pos (Nat.gcd_le_right U hV) (Nat.gcd_pos_of_pos_right U hV))
      (ih _ _ (Nat.mul_pos (by decide) hV))

private theorem mul_bits (a b : ℕ) : (a*b).size ≤ a.size+b.size+1 := by
  have h := Nat.mul_le_mul (Nat.lt_size_self a).le (Nat.lt_size_self b).le
  rw [← pow_add] at h
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

private theorem pow_bits (a b : ℕ) : (a^b).size ≤ a.size*b+1 := by
  have h := Nat.pow_le_pow_left (Nat.lt_size_self a).le b
  rw [← pow_mul] at h
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

theorem supported {B : ℕ} (U V a t : ℕ) (hV : 0 < V)
    (up : (U*20^t).size ≤ B) (vp : (V*19^t).size ≤ B)
    (ap : (a*Mesh.widthProduct U V t).size ≤ B) : MeshPass.supported B U V a t := by
  induction t generalizing U V a with
  | zero => trivial
  | succ t ih =>
    have lu := Nat.one_le_pow (t+1) 20 (by decide)
    refine ⟨(Nat.size_le_size (Nat.le_mul_of_pos_right U lu)).trans up,
      (Nat.size_le_size (Nat.le_mul_of_pos_right V (Nat.one_le_pow (t+1) 19 (by decide)))).trans vp,
      (Nat.size_le_size (Nat.le_mul_of_pos_right a (widthProduct_pos U V hV (t+1)))).trans ap,
      ih _ _ _ (Nat.mul_pos (by decide) hV) ?_ ?_ ?_⟩
    · rwa [show 20*U*20^t=U*20^(t+1) by rw [pow_succ]; ring]
    · rwa [show 19*V*19^t=V*19^(t+1) by rw [pow_succ]; ring]
    · simpa only [Mesh.widthProduct,Nat.mul_assoc] using ap

private theorem initial_numerator (n : ℕ) (ell : ℚ) :
    (Mesh.firstNum n ell).size ≤ 3*n+ell.num.natAbs.size+4 := by
  have p := pow_bits n 3
  have u := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have a : (n^3+1).size ≤ (n^3).size+1 := Nat.size_le.mpr (by
    have h := Nat.lt_size_self (n^3)
    rw [pow_succ 2]; omega)
  exact (mul_bits _ _).trans (by omega)

private theorem initial_denominator (n : ℕ) (ell : ℚ) :
    (Mesh.firstDen n ell).size ≤ 3*n+ell.den.size+2 := by
  have p := pow_bits n 3
  have u := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  exact (mul_bits _ _).trans (by omega)

theorem stack_bound {n T : ℕ} (ell : ℚ) (num : ell.num.natAbs.size ≤ T) (den : ell.den.size ≤ T) :
    (Mesh.firstNum n ell*20^(computedDepth n+1)).size ≤ Bounds.budget n T ∧
    (Mesh.firstDen n ell*19^(computedDepth n+1)).size ≤ Bounds.budget n T := by
  have depth := computedDepth_le_searchBound n
  unfold depthSearchBound at depth
  have A := initial_numerator n ell
  have D := initial_denominator n ell
  have up := pow_bits 20 (computedDepth n+1)
  have vp := pow_bits 19 (computedDepth n+1)
  change (20^(computedDepth n+1)).size ≤ 5*(computedDepth n+1)+1 at up
  change (19^(computedDepth n+1)).size ≤ 5*(computedDepth n+1)+1 at vp
  have lim : 3*n+T+5*(304*(n+1)^6+1)+8 ≤ Bounds.budget n T := by
    unfold Bounds.budget; ring_nf; omega
  exact ⟨(mul_bits ..).trans (by omega),(mul_bits ..).trans (by omega)⟩

theorem reached {r : Reduction} {a : Input} {g : Model.Gamma a.n} {ell : ℚ}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g)
    (width : (Request.root (a := a) g ell).widthOK) :
    MeshPass.supported (Bounds.budget a.n (payloadBits a)) (Mesh.firstNum a.n ell) (Mesh.firstDen a.n ell)
      (seed a.B g.p ell) (computedDepth a.n+1) := by
  have raw (z : ℤ) (hz : z ∈ wordsQ ell) := width z (List.mem_append_right _ hz)
  have limits := stack_bound (n := a.n) ell (raw ell.num (by simp [wordsQ]))
    (raw ell.den (by simp [wordsQ]))
  apply supported _ _ _ _ (Nat.mul_pos (pow_pos a.valid.1 _) ell.den_pos) limits.1 limits.2
  change (seed a.B g.p ell * Mesh.widthProduct (Mesh.firstNum a.n ell) (Mesh.firstDen a.n ell)
    (computedDepth a.n+1)).size ≤ _
  rw [seed_product]
  exact (Domain.root_mesh_size he hg).trans (by unfold Bounds.budget; ring_nf; omega)

end LinftySVP.Layered.Main.Impl.Grid.MeshRange
