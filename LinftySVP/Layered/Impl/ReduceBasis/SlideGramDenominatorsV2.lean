import LinftySVP.Layered.Impl.ReduceBasis.KernGram
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeWidthsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGramSize
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

/-- One denominator for the whole matrix keeps a matrix product from charging
one copy of the denominator for each summand. -/
structure Common {m n} (A : Mat m n) (w : ℕ) : Prop where
  bound : ∃ D : ℕ, 0<D ∧ D.size≤w ∧ (∀ i j, (A i j).den∣D) ∧ ∀ i j, |(A i j:ℝ)|≤(2:ℝ)^w

theorem Common.mono {m n u v} {A : Mat m n} (h : Common A u) (le : u≤v) : Common A v := by
  obtain ⟨D,pos,sz,den,mag⟩ := h.bound
  exact ⟨D,pos,sz.trans le,den,fun i j => (mag i j).trans (pow_le_pow_right₀ (by norm_num) le)⟩

theorem Common.input {m d} (B : Mat m d) : Common B (C5.width B) := by
  have h := Encoding.denLcm_size_le B
  refine ⟨denLcm B,denLcm_pos B,by unfold C5.width; omega,Matrix.den_dvd_iff.mp (dvd_refl B.den),?_⟩
  intro i j
  exact (abs_entry_lt_two_pow_size B i j).le.trans (pow_le_pow_right₀ (by norm_num) (by unfold C5.width; omega))

theorem Common.select {m d r c w} {A : Mat m d} (h : Common A w) (f : Fin r → Fin m) (g : Fin c → Fin d) :
    Common (A.submatrix f g) w := by
  obtain ⟨D,pos,sz,den,mag⟩ := h.bound
  exact ⟨D,pos,sz,fun i j => den (f i) (g j),fun i j => mag (f i) (g j)⟩

theorem Common.transpose {m n w} {A : Mat m n} (h : Common A w) : Common A.transpose w := by
  obtain ⟨D,pos,sz,den,mag⟩ := h.bound
  exact ⟨D,pos,sz,fun i j => den j i,fun i j => mag j i⟩

theorem Common.one (m : ℕ) : Common (1 : Mat m m) 1 := by
  refine ⟨1,by decide,by decide,?_,?_⟩
  all_goals intro i j; by_cases eq : i=j <;> simp [Matrix.one_apply,eq]

theorem Common.mul {m n k x y} {A : Mat m n} {B : Mat n k} (a : Common A x) (b : Common B y) :
    Common (A*B) (x+y+n) := by
  obtain ⟨D,posD,szD,ad,ax⟩ := a.bound
  obtain ⟨E,posE,szE,bd,by'⟩ := b.bound
  refine ⟨D*E,Nat.mul_pos posD posE,(Encoding.natSize_mul_le ..).trans (by omega),?_,?_⟩
  · intro i j
    exact sum_den_dvd _ _ _ (fun t _ => (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (ad i t) (bd t j)))
  · intro i j
    simp only [Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul]
    calc
      _ ≤ ∑ t : Fin n, |(A i t:ℝ)*(B t j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin n, (2:ℝ)^x*2^y := Finset.sum_le_sum (fun t _ => by
        rw [abs_mul]; exact mul_le_mul (ax i t) (by' t j) (abs_nonneg _) (by positivity))
      _ = n*((2:ℝ)^x*2^y) := by simp
      _ ≤ (2:ℝ)^n*(2^x*2^y) := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self : n<2^n).le) (by positivity)
      _ = _ := by rw [pow_add,pow_add]; ring

theorem Common.sub {m n x y} {A B : Mat m n} (a : Common A x) (b : Common B y) : Common (A-B) (x+y+1) := by
  obtain ⟨D,posD,szD,ad,ax⟩ := a.bound
  obtain ⟨E,posE,szE,bd,by'⟩ := b.bound
  refine ⟨D*E,Nat.mul_pos posD posE,(Encoding.natSize_mul_le ..).trans (by omega),
    fun i j => (Rat.sub_den_dvd _ _).trans (Nat.mul_dvd_mul (ad i j) (bd i j)),?_⟩
  intro i j
  have ha := (ax i j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_add_right x y))
  have hb := (by' i j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_add_left y x))
  simp only [Matrix.sub_apply,Rat.cast_sub,pow_succ]
  exact (abs_sub _ _).trans (by linarith)

theorem Common.entry {m n w} {A : Mat m n} (h : Common A w) (i : Fin m) (j : Fin n) :
    (encRat (A i j)).length≤6*w+3 := by
  obtain ⟨D,pos,sz,den,mag⟩ := h.bound
  have count := encRat_length_le_of_abs_le_pow _ D w pos (den i j) (mag i j)
  omega

private theorem magnitude (q : ℚ) {w} (le : (encRat q).length≤w) : |(q:ℝ)|≤(2:ℝ)^w := by
  rw [Encoding.encRat_length] at le
  have bound : (q.num.natAbs:ℝ)≤(2:ℝ)^w := by exact_mod_cast (Nat.size_le.mp (by omega)).le
  have eq : (q.num:ℝ)=(q:ℝ)*q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
  have absEq : (q.num.natAbs:ℝ)=|(q:ℝ)| *q.den := by
    simp only [Nat.cast_natAbs,Int.cast_abs,eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ)≤q.den)]
  rw [absEq] at bound
  exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast q.den_pos)).trans bound

def inverseWidth (n w : ℕ) := 2*(2*(n*n+n*w)+4*(n*w+1)+3)+n*w+1

theorem Common.inv {n w} {A : Mat n n} (a : Common A w) : Common A⁻¹ (inverseWidth n w) := by
  obtain ⟨D,pos,sz,ad,mag⟩ := a.bound
  let K := 2*(n*n+n*w)+4*(n*w+1)+3
  let q := A.det⁻¹
  have ns := Nat.mul_le_mul_left n sz
  have det : (encRat q).length≤K := by
    rw [show q=A.det⁻¹ from rfl,encRat_inv_length]
    exact (encRat_det_length_le A D w pos ad mag).trans (by dsimp [K]; omega)
  have adj (i j : Fin n) : (encRat (A.adjugate i j)).length≤K :=
    (encRat_adjugate_length_le A D w pos ad mag i j).trans (by dsimp [K]; omega)
  have denAdj (i j : Fin n) : (A.adjugate i j).den ∣ D^n := by
    rw [Matrix.adjugate_apply]
    apply det_den_dvd_pow
    intro x y
    by_cases ix : x=j
    · subst x; by_cases iy : y=i <;> simp [Matrix.updateRow_apply,iy]
    · simpa [Matrix.updateRow_apply,ix] using ad x y
  have invAt (i j : Fin n) : A⁻¹ i j=q*A.adjugate i j := by rw [Matrix.inv_def,Ring.inverse_eq_inv]; rfl
  refine ⟨q.den*(D^n),Nat.mul_pos q.den_pos (pow_pos pos _),?_,?_,?_⟩
  · have sd := det
    rw [Encoding.encRat_length] at sd
    have dp := natSize_pow_le D n
    exact (Encoding.natSize_mul_le ..).trans (by change _≤2*K+n*w+1; omega)
  · intro i j; rw [invAt]; exact (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul dvd_rfl (denAdj i j))
  · intro i j
    rw [invAt,Rat.cast_mul,abs_mul]
    have large := mul_le_mul (magnitude q det) (magnitude _ (adj i j)) (abs_nonneg _) (by positivity)
    apply large.trans
    rw [←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    change K+K≤2*K+n*w+1
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGramSize
