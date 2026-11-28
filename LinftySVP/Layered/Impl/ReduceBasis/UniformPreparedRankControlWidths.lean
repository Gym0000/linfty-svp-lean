import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReserveScale
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLinearLayers
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRepsBill

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open ModelWidths
open private C5.init_width from LinftySVP.Layered.Proofs.C5.Cost
open private UniformPrepared.billFields from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRepsBill
set_option linter.unusedSimpArgs false

theorem nat_wq (n : ℕ) : UniformPreparedScore.wq (n:ℚ)=n.size+1 := by
  simp only [UniformPreparedScore.wq,Rat.num_natCast,Rat.den_natCast]; rfl

theorem control_words {m r x W} (B : Mat m (r+1)) (rk : FullColRank B) (i : ℕ) (hi : i≤layerFuel B)
    (hx : 4≤x) (hw : 1≤W) (hm : m≤x) (hd : r+1≤x) (wb : width B≤W) :
    let S := dataReserve x W
    (thresholdBudget B i).width ≤ wordReserve x W ∧ Rational.Width (Layer.lowerValue B i) (scoreCap m (r+1) S) ∧
    childStartWords B i ≤ wordReserve x W ∧ i.size ≤ S := by
  let S := dataReserve x W
  obtain ⟨base,_,input,limits⟩ := scale_basics hx hw
  obtain ⟨_,tiny,_⟩ := scale_words (m:=m) hx hw hm hd
  obtain ⟨iw,control,target⟩ := model_index_target B rk i hi hm hd wb
  have ic : indexCap x W ≤ targetCap x W := by dsimp only [targetCap]; omega
  have square := (SlideVolume.operands B rk (Fin.last r)).2.1
  have gs : SlideVolume.volumeWidth B ≤ targetCap x W := (by dsimp only [Layer.controlWidth]; omega : _ ≤ Layer.controlWidth B).trans control
  have wI : UniformPreparedScore.wq (i:ℚ) ≤ i.size+1 := (nat_wq i).le
  have wI2 : UniformPreparedScore.wq ((i*i:ℕ):ℚ) ≤ 2*i.size+1 := by rw [nat_wq]; have := Encoding.natSize_mul_le i i; omega
  have wGs := wq_le_twice square
  have thr : thresholdOperands B i ≤ 2*targetCap x W+1 := by unfold thresholdOperands; omega
  have low : Rational.Width (Layer.lowerValue B i) (scoreCap m (r+1) S) := by
    have ni := UniformPreparedScore.width_of (i:ℚ) wI
    have spend := scoreCap_small m (r+1) S
    change Rational.Width ((i:ℚ)^2*gsSq B (Fin.last r)) _
    rw [pow_two]
    exact MV.width_mono (MV.width_times (MV.width_times ni ni) square) (by dsimp only [S] at *; omega)
  have it : i.size≤S := by dsimp only [S]; omega
  have tz : targetOperands B i ≤ 2*S+1 := by
    apply max_le (wI.trans (by omega))
    apply Finset.sup_le
    intro j _
    have cell := wq_le_twice (SlideArrayCost.widthAt B j (Fin.last r) wb)
    have p := wq_le_twice (MV.point_word (Layer.targetValue B i) j target)
    dsimp only [S] at *; omega
  have bm := basisMeterWords_le (initCols B)
  have bwm := (C5.init_width B).trans wb
  have pm := pointMeterWords_le (Layer.targetValue B i)
  constructor
  · change max (max 1 i.size) (2*thresholdOperands B i+1) ≤ _
    dsimp only [S] at *; omega
  · refine ⟨low,?_,it⟩
    change max (max (max 1 i.size) (2*targetOperands B i+1)) (max (basisMeterWords _) (pointMeterWords _)) ≤ _
    dsimp only [S] at *; omega

theorem repsBill_le {S} (n W fuel ops pk : ℕ) (lit : 7≤S) (nw : n.size≤S) (ww : W.size≤S)
    (fw : fuel.size≤S) (ow : ops.size≤S) (pw : pk.size≤S) : (repsBillBudget n W fuel ops pk).width ≤ 32*(S+8) := by
  have f := scalar_image_width (seqs UniformPrepared.repsBillParts) (UniformPrepared.billFields n W fuel ops pk) (W:=S) (by omega) (by
    intro rz hz
    simp only [UniformPrepared.billFields,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.zero_le _
    · change 1≤_; omega
    · change 2≤_; omega
    exacts [ww,nw,ow,pw,fw])
  apply f.trans
  change max (max (2*max (2*(2*(2*(S+4+1)))) (bits (64:ℤ))+1+1+1)
    (2*max (2*(2*(2*(S+4+1)))) (bits (64:ℤ))+1+1)+1) (bits 0) ≤ _
  have a : bits (64:ℤ)=7 := rfl
  have b : bits (0:ℤ)=0 := rfl
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
