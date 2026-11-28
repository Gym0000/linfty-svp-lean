import LinftySVP.Layered.Proofs.C5.WorkBitsPower

/-! The prepared solver scans at most the stated number of entries,
charging the width of a single entry at every probe. -/
namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial FasterSVP.GDD26.A4Math
open private layerInput layerLog enumWidth layerEntry layerWords enumWords walkWords residualWidth
  vectorWidth coefficientExponent coordinateSize productSize inverseSize scoreBits rankWords
  preparedSteps rankSteps layerSteps prepared_scan Scan.work from LinftySVP.Layered.Proofs.C5.Cost

private theorem scan_words {x : ℕ} (hx : Large x) : rankWords x ≤ x^4096 := by
  have coord {u k : ℕ} (w : u ≤ x^k) : coordinateSize u ≤ x^(16*(k+1)+32) := by
    unfold coordinateSize productSize inverseSize
    cwork_bound hx
  have ll : layerLog x ≤ x^8 := by unfold layerLog; cwork_bound hx
  have y : layerInput x ≤ x^16 := by unfold layerInput; cwork_bound hx
  have cy := coord y
  have cx := coord (power_one (le_refl x))
  have entry : layerEntry x ≤ x^512 := by
    unfold layerEntry enumWidth vectorWidth coefficientExponent
    cwork_bound hx
  have ew : enumWords (layerInput x) ≤ x^512 := by
    unfold enumWords walkWords residualWidth vectorWidth coefficientExponent
    cwork_bound hx
  have lw : layerWords x ≤ x^1024 := by unfold layerWords; cwork_bound hx
  have sc : scoreBits x ≤ x^1024 := by unfold scoreBits productSize; cwork_bound hx
  unfold rankWords vectorWidth coefficientExponent
  cwork_bound hx

theorem prepared_at {x m d} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (w : width B ≤ x) {H} (cap : LayerCap B H) :
    (svpPrepared B).work ≤ 4^d*(H+1)*x^100000 ∧ zwidth (svpPrepared B).out ≤ x^100 := by
  have r := prepared_scan B h w (Or.inr cap)
  have rwds := scan_words hx
  have steps : preparedSteps x ≤ x^64 := by
    unfold preparedSteps rankSteps layerSteps layerInput layerLog
    cwork_bound hx
  constructor
  · apply (Scan.work r.1).trans
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    unfold arithmeticFee
    cwork_bound hx
  · apply r.2.trans
    unfold vectorWidth coefficientExponent coordinateSize productSize inverseSize
    cwork_bound hx

/-- Explicit parity-layer cap used by the conditioned solver. -/
theorem conditioned_cap {m d} (B : Mat m d) (hd : 0 < d) (h : FullColRank B) :
    LayerCap (applyChange B (conditioner B).out) (32*(d+1)^5) := by
  intro j
  let C := applyChange B (conditioner B).out
  let P := block C 0 (j.val+1)
  have rc : FullColRank C := by
    exact fullColRank_mul_intMatrix _ h _ (conditioner_unit B h)
  dsimp only
  intro z
  obtain ⟨u,hu,ub⟩ := dual_parity_radius P (by omega) (block_rank _ rc 0 _ (by omega)) z
  refine ⟨u,hu,?_⟩
  let g := Real.sqrt (gsSq C j : ℝ)
  have ratio := conditioned_dual B hd h j
  change 1 ≤ 32*((d : ℝ)+1)^3*g*lambda1 (dual P) at ratio
  have nn : 0 ≤ g := Real.sqrt_nonneg _
  have nu : 0 ≤ FasterSVP.GDD26.norm (position P u) := Real.sqrt_nonneg _
  have idx : ((j.val+1 : ℕ) : ℝ) ≤ (d : ℝ)+1 := by exact_mod_cast (by omega : j.val+1 ≤ d+1)
  have bound : FasterSVP.GDD26.norm (position P u) ≤ (32*((d : ℝ)+1)^5)*g := by
    calc
      _ ≤ FasterSVP.GDD26.norm (position P u)*(32*((d : ℝ)+1)^3*g*lambda1 (dual P)) :=
        le_mul_of_one_le_right nu ratio
      _ = (32*((d : ℝ)+1)^3*g)*(FasterSVP.GDD26.norm (position P u)*lambda1 (dual P)) := by ring
      _ ≤ (32*((d : ℝ)+1)^3*g)*(((j.val+1 : ℕ) : ℝ)^2) :=
        mul_le_mul_of_nonneg_left ub (by positivity)
      _ ≤ (32*((d : ℝ)+1)^3*g)*(((d:ℝ)+1)^2) := by gcongr
      _ = _ := by ring
  have sq := pow_le_pow_left₀ nu bound 2
  have n₁ : 0 ≤ normSq (position P u) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have n₂ : 0 ≤ gsSq C j := by unfold gsSq normSq; positivity
  dsimp only [FasterSVP.GDD26.norm,g] at sq
  rw [Real.sq_sqrt (by exact_mod_cast n₁),mul_pow,Real.sq_sqrt (by exact_mod_cast n₂)] at sq
  exact_mod_cast sq

theorem mapped_at {x m d H b p k j} (hx : Large x) (B : Mat m d) (r : Run (Change d))
    (h : FullColRank B) (w : width B ≤ x) (hu : IsUnit r.out.det)
    (cap : LayerCap (applyChange B r.out) H) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (setup : r.work ≤ b^d*x^p) (height : 4^d*(H+1) ≤ b^d*x^j)
    (sizes : width (intMatrixRat r.out)+width (applyChange B r.out) ≤ x^k) :
    (mappedSVP B r).work ≤ b^d*x^(p+100000*k+j+100) := by
  let T := applyChange B r.out
  have tw : width T ≤ x^k := (Nat.le_add_left ..).trans sizes
  have uw : width (intMatrixRat r.out) ≤ x^k := (Nat.le_add_right ..).trans sizes
  obtain ⟨work,out⟩ := prepared_at (hx.pow hk) T (fullColRank_mul_intMatrix B h _ hu) tw cap
  rw [←pow_mul] at work out
  have cells := work.trans (Nat.mul_le_mul_right _ height)
  have fee : arithmeticFee (width B+width T+width (intMatrixRat r.out)+zwidth (svpPrepared T).out) ≤
      x^(1000*k+100) := by unfold arithmeticFee; cwork_bound hx
  have pay := fee.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < b) d))
  rw [mapped_work_eq]
  apply (Nat.add_le_add (Nat.add_le_add setup cells) pay).trans
  rw [Nat.mul_assoc,←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  cwork_bound hx

theorem basic_at {x m d} (hx : Large x) (B : Mat m d) (h : FullColRank B) (w : width B ≤ x) :
    (basicMV B).work ≤ 8^d*x^100000000 := by
  have ll := lll_bits_work_explicit B h
  have cap : 51216629475208522332170872770886202304171*(width B)^224 ≤ x^230 :=
    power_raise hx (power_mul (power_literal hx (by decide)) (power_pow 224 (power_one w))) (by decide)
  have bound := ll.trans cap
  have uw : width (intMatrixRat (lll B).out)+width (applyChange B (lll B).out) ≤ x^230 := by omega
  have setup : (lll B).work ≤ 8^d*x^230 := (show (lll B).work ≤ x^230 by omega).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have dx : d ≤ x := by unfold width at w; omega
  have hh : 2^((d+1)/2) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  have one := Nat.one_le_pow d 2 (by decide)
  have sh : 4^d*(2^((d+1)/2)*(d+1)+1) ≤ 8^d*x^4 := by
    calc
      _ ≤ 4^d*(2^d*(d+1)+2^d) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hh) one)
      _ = 8^d*(d+1+1) := by rw [show (8:ℕ)^d = 4^d*2^d by rw [←mul_pow]; rfl]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by cwork_bound hx)
  apply (mapped_at hx B (lll B) h w (lll_unit B) (basic_height B h) (by decide) (by decide) setup sh uw).trans
  exact Nat.mul_le_mul_left _ (power_raise hx le_rfl (by decide))

end LinftySVP.Layered.Main.C5.WorkBits
