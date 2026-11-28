import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCVP
import LinftySVP.Layered.Impl.ReduceBasis.MVMetricWidthsV2
import LinftySVP.Layered.Impl.ReduceBasis.MVRatioPath

/-! Model-level width and monotonicity invariants for the CVPP side
(`face`, `scale`, `walk`, `Dyadic.descend`, `cvp`). All rational ratios,
residuals, intermediate scales, and ledger words fit below `enumWords`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private Rational.raw_value from LinftySVP.Layered.Impl.ReduceBasis.Rational

/-! ### Rational division width and face-ratio bounds -/

theorem width_div {x y : ℚ} {A B : ℕ} (hx : Rational.Width x A) (hy : Rational.Width y B) :
    Rational.Width (x / y) (A + B) := by
  let num := x.num * (y.den : ℤ)
  let den := (x.den : ℤ) * y.num
  have hn : bits num ≤ A + B := (Random.bits_mul_le ..).trans (Nat.add_le_add hx.num hy.den)
  have hd : bits den ≤ A + B := (Random.bits_mul_le ..).trans (Nat.add_le_add hx.den hy.num)
  have canonical (p q : ℤ) (pos : 0 < q) (hp : bits p ≤ A + B) (hq : bits q ≤ A + B) :
      Rational.Width ((p : ℚ) / (q : ℚ)) (A + B) :=
    let h := Implementation.FractionNormalize.canonical_width p q pos (A + B) hp hq
    ⟨h.1, h.2⟩
  rw [← show (num : ℚ) / (den : ℚ) = x / y from Rational.raw_value .div x y]
  rcases lt_trichotomy den 0 with neg | zero | pos
  · have hn' : bits (-num) ≤ A + B := by simpa [bits, FasterSVP.RAM.bits] using hn
    have hd' : bits (-den) ≤ A + B := by simpa [bits, FasterSVP.RAM.bits] using hd
    simpa using canonical (-num) (-den) (neg_pos.mpr neg) hn' hd'
  · rw [zero, Int.cast_zero, div_zero]
    exact ⟨Nat.zero_le _, (show 1 ≤ y.den.size from Nat.size_pos.mpr y.den_pos).trans (hy.den.trans (Nat.le_add_left B A))⟩
  · exact canonical num den pos hn hd

def ratioTermW (d W : ℕ) : ℕ := W + 2 * rowWidth d W
def ratioSumW (m d W : ℕ) : ℕ := 1 + m * (ratioTermW d W + 1)
def ratioValW (m d W : ℕ) : ℕ := W + 3 * ratioSumW m d W + 1

theorem ratio_f_width {m d W} (B : Mat m d) (t : Point m) (z : Coeff d) (i : Fin m)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wz : zwidth z ≤ W) :
    Rational.Width (t i * position B z i) (ratioTermW d W) :=
  MV.width_mono (MV.width_times (MV.point_word t i wt) (MV.position_width B z i wb wz))
    (by unfold ratioTermW; omega)

theorem ratio_g_width {m d W} (B : Mat m d) (z : Coeff d) (i : Fin m)
    (wb : width B ≤ W) (wz : zwidth z ≤ W) :
    Rational.Width ((position B z i) ^ 2) (ratioTermW d W) := by
  rw [pow_two]
  exact MV.width_mono (MV.width_times (MV.position_width B z i wb wz) (MV.position_width B z i wb wz))
    (by unfold ratioTermW; omega)

theorem ratio_dot_prefix_width {m d W} (B : Mat m d) (t : Point m) (z : Coeff d) (k : ℕ) (hk : k ≤ m)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wz : zwidth z ≤ W) :
    Rational.Width (qsum (fun i => t i * position B z i) k) (ratioSumW m d W) :=
  MV.width_mono (MV.width_sum _ (fun i => ratio_f_width B t z i wb wt wz) k hk)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 1)

theorem ratio_len_prefix_width {m d W} (B : Mat m d) (z : Coeff d) (k : ℕ) (hk : k ≤ m)
    (wb : width B ≤ W) (wz : zwidth z ≤ W) :
    Rational.Width (qsum (fun i => (position B z i) ^ 2) k) (ratioSumW m d W) :=
  MV.width_mono (MV.width_sum _ (fun i => ratio_g_width B z i wb wz) k hk)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 1)

theorem faceRatio_width {m d W} (B : Mat m d) (t : Point m) (z : Coeff d)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wz : zwidth z ≤ W) :
    Rational.Width (faceRatio B t z) (ratioValW m d W) := by
  have hd := ratio_dot_prefix_width B t z m le_rfl wb wt wz
  have hdiv := width_div (MV.width_plus hd hd) (ratio_len_prefix_width B z m le_rfl wb wz)
  have eq : (qsum (fun i => t i * position B z i) m + qsum (fun i => t i * position B z i) m) /
      qsum (fun i => (position B z i) ^ 2) m = faceRatio B t z := by
    simp [faceRatio, FasterSVP.GDD26.normSq, dotProduct, qsum_full, two_mul]
  rw [eq] at hdiv
  exact MV.width_mono hdiv (by unfold ratioValW; omega)

theorem ceil_div_bits {q : ℚ} {W : ℕ} (hq : 0 ≤ q) (hw : Rational.Width q W) :
    bits ((-q.num) / (q.den : ℤ)) ≤ W ∧ bits (-((-q.num) / (q.den : ℤ))) ≤ W ∧ (⌈q⌉₊).size ≤ W := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hdiv : (-q.num) / (q.den : ℤ) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (neg_nonpos.mpr hn) (by exact_mod_cast q.den_pos)
  have hceil_le : ⌈q⌉₊ ≤ q.num.natAbs := by
    apply Nat.ceil_le.mpr
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ ≤ (q.num : ℚ) := div_le_self (by exact_mod_cast hn) (by exact_mod_cast q.den_pos)
      _ = (q.num.natAbs : ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
  have hceil := Dyadic.ceil_word q
  have hnat : ((-q.num) / (q.den : ℤ)).natAbs = ⌈q⌉₊ := by omega
  have b : (⌈q⌉₊).size ≤ W := (Nat.size_le_size hceil_le).trans hw.num
  simpa only [bits, FasterSVP.RAM.bits, Int.natAbs_neg, hnat] using And.intro b (And.intro b b)

/-! ### Polynomial bounds against `64 * (E + 4)^4` -/

/-! ### `Face.scanned` monotonicity and ratio widths -/

theorem face_absorb_le {m d} (B : Mat m d) (t : Point m) (r : C5.Run (ℚ × Coeff d)) (v : Coeff d) :
    r.localOps + 1 ≤ (Face.absorb B t r v).localOps ∧ r.peak ≤ (Face.absorb B t r v).peak := by
  simp only [Face.absorb, Bind.bind, C5.arithmetic, C5.arithmeticFee]
  have hpos : 0 < 64 * (width B + pwidth t + zwidth v + 2) ^ 8 := by positivity
  exact ⟨by omega, le_max_left _ _⟩

theorem face_scanned_mono {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :
    ∀ k ≤ V.length,
      (Face.scanned B t V ops pk k).localOps ≤ ops + (C5.face B t V).localOps ∧
      (Face.scanned B t V ops pk k).peak ≤ max pk (C5.face B t V).peak := by
  have step : ∀ k < V.length,
      (Face.scanned B t V ops pk k).localOps ≤ (Face.scanned B t V ops pk (k + 1)).localOps ∧
      (Face.scanned B t V ops pk k).peak ≤ (Face.scanned B t V ops pk (k + 1)).peak := fun k hk => by
    have e := Face.scanned_next B t V ops pk ⟨k, hk⟩
    simp only [Fin.getElem_fin] at e
    have h := face_absorb_le B t (Face.scanned B t V ops pk k) V[k]
    rw [e]
    exact ⟨by omega, h.2⟩
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    subst (by omega)
    rw [Face.scanned_full]
    exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    have h1 := step k (by omega)
    have h2 := ih (k + 1) (by omega) (by omega)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem face_scanned_len_le {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :
    ∀ k ≤ V.length, ops + k ≤ (Face.scanned B t V ops pk k).localOps := by
  intro k hk
  induction k with
  | zero => simp [Face.scanned, Face.seedRun]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := face_absorb_le B t (Face.scanned B t V ops pk k) V[k]
    have e := Face.scanned_next B t V ops pk ⟨k, hk⟩
    simp only [Fin.getElem_fin] at e
    rw [e]
    omega

theorem face_localOps_ge_len {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) :
    V.length ≤ (C5.face B t V).localOps := by
  have h := face_scanned_len_le B t V 0 0 V.length le_rfl
  rw [Face.scanned_full] at h
  simpa using h

theorem face_scanned_width {m d W} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wv : ∀ v ∈ V, zwidth v ≤ W) :
    ∀ k ≤ V.length, Rational.Width (Face.scanned B t V ops pk k).out.1 (ratioValW m d W) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Face.scanned, List.take_zero, List.foldl_nil, Face.seedRun]
    exact ⟨by simp [bits, FasterSVP.RAM.bits], by
      change bits ((1 : ℕ) : ℤ) ≤ ratioValW m d W
      have : bits ((1 : ℕ) : ℤ) = 1 := rfl
      unfold ratioValW; omega⟩
  | succ k ih =>
    rw [Face.scanned_next B t V ops pk ⟨k, hk⟩]
    change Rational.Width (Face.choose (Face.scanned B t V ops pk k).out (faceRatio B t V[k]) V[k]).1 _
    unfold Face.choose
    split_ifs
    · exact faceRatio_width B t V[k] wb wt (wv V[k] (List.getElem_mem hk))
    · exact ih (by omega)

theorem face_out_width {m d W} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wv : ∀ v ∈ V, zwidth v ≤ W) :
    Rational.Width (C5.face B t V).out.1 (ratioValW m d W) := by
  have h := face_scanned_width B t V 0 0 wb wt wv V.length le_rfl
  rw [Face.scanned_full] at h
  exact h

/-! ### `walk`, `Dyadic.descend`, and `cvp` bounds -/

theorem walk_succ_facts {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (s k : ℕ) (z : Coeff d) :
    let r := Walk.choice B t V z
    let w := C5.walk B V t s (k + 1) z
    r.localOps ≤ w.localOps ∧ r.peak ≤ w.peak ∧
    Walk.stepWidth B t V s z ≤ w.peak ∧
    Walk.fee B t V s z ≤ w.localOps ∧
    ((s : ℚ) < r.out.1 →
      let next := C5.walk B V t s k (Walk.moved s z r.out.2)
      Walk.fee B t V s z + next.localOps = w.localOps ∧
      next.peak ≤ w.peak ∧
      Walk.fee B t V s z + Walk.lastFee k ≤ w.localOps) := by
  intro r w
  have hm := Walk.model_step B V t s k z
  change w = _ at hm
  have hops : w.localOps = Walk.fee B t V s z + (Walk.tailRun B V t s k z).localOps := congrArg C5.Run.localOps hm
  have hpk : w.peak = max (Walk.peakAt B t V s z) (Walk.tailRun B V t s k z).peak := congrArg C5.Run.peak hm
  refine ⟨by dsimp only [r]; unfold Walk.fee at hops; omega,
    by dsimp only [r]; unfold Walk.peakAt at hpk; omega,
    by unfold Walk.peakAt at hpk; omega, by omega, fun act => ?_⟩
  have htail : Walk.tailRun B V t s k z = C5.walk B V t s k (Walk.moved s z r.out.2) := by
    simp [Walk.tailRun, r, act]
  rw [htail] at hops hpk
  refine ⟨hops.symm, by omega, ?_⟩
  cases k with
  | zero =>
    simp [Walk.lastFee, C5.walk, C5.paid] at hops ⊢
    omega
  | succ j =>
    simp [Walk.lastFee]
    omega

theorem descend_succ_facts {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (n s : ℕ) (z : Coeff d) :
    let w := C5.walk B V t s (2 ^ d) z
    let rest := Dyadic.descend B V t n (s / 2) w.out
    (Dyadic.descend B V t (n + 1) s z).localOps = w.localOps + rest.localOps ∧
    (Dyadic.descend B V t (n + 1) s z).peak = max w.peak rest.peak :=
  ⟨rfl, rfl⟩

theorem cvp_le_enumerate {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    (C5.cvp B V t).localOps ≤ (C5.enumerate B V t).localOps ∧
    (C5.cvp B V t).peak ≤ (C5.enumerate B V t).peak := by
  have h1 := enumerate_localOps B V t
  have h2 := enumerate_peak B V t
  exact ⟨by omega, by omega⟩

theorem cvp_split {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    (C5.cvp B V t).localOps = (C5.face B t V).localOps + (CVP.tailResult B V t).localOps ∧
    (C5.cvp B V t).peak = max (C5.face B t V).peak (CVP.tailResult B V t).peak := by
  have hm := CVP.model_eq B V t
  exact ⟨congrArg C5.Run.localOps hm, congrArg C5.Run.peak hm⟩

theorem cvp_height_le_peak {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    CVP.height B V t + 1 ≤ (C5.cvp B V t).peak := by
  have hs := (cvp_split B V t).2
  have ht : (CVP.tailResult B V t).peak =
      max (C5.walk B V t (2 ^ CVP.height B V t) (2 ^ d) 0).peak
          (Dyadic.descend B V t (CVP.height B V t) (2 ^ CVP.height B V t / 2)
            (C5.walk B V t (2 ^ CVP.height B V t) (2 ^ d) 0).out).peak := rfl
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ d = k + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  have hw := (walk_succ_facts B V t (2 ^ CVP.height B V t) k 0).2.2.1
  rw [← hk] at hw
  have hpow : (2 ^ CVP.height B V t).size = CVP.height B V t + 1 := Nat.size_pow
  unfold Walk.stepWidth Walk.arg at hw
  omega

/-! ### Basic `enumBase` and arrangement bounds -/

theorem m_le_width {m d} (B : Mat m d) : m ≤ C5.width B := by unfold C5.width; omega
theorem d_le_width {m d} (B : Mat m d) : d ≤ C5.width B := by unfold C5.width; omega
theorem one_le_width {m d} (B : Mat m d) : 1 ≤ C5.width B := by unfold C5.width; omega
theorem pwidth_le_base {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) :
    pwidth t ≤ enumBase B t V := by unfold enumBase; omega
theorem coeffWords_le_base {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) :
    coeffWords V ≤ enumBase B t V := by unfold enumBase; omega
theorem cvp_peak_le_base {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) :
    (C5.cvp B V t).peak ≤ enumBase B t V :=
  (cvp_le_enumerate B V t).2.trans (peak_le_base B t V)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
