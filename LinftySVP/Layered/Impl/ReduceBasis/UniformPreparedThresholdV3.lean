import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRational
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerParts
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTarget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV FasterSVP.GDD26
set_option linter.unusedSimpArgs false

noncomputable def thresholdOperands {m r} (B : Mat m (r+1)) (i : ℕ) :=
  max (UniformPreparedScore.wq ((i*i:ℕ):ℚ)) (UniformPreparedScore.wq (gsSq B (Fin.last r)))

noncomputable def thresholdBudget {m r} (B : Mat m (r+1)) (i : ℕ) : Budget :=
  let W := thresholdOperands B i
  ⟨2+(74+60*W),257,max (max 1 i.size) (2*W+1)⟩

theorem thresholdIn {m r p s vp tb n : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (i : ℕ) :
    FragmentIn (seqs Layer.lowerParts) Layer.lowerRegs (fun u => Layer.Frame B V p s vp tb n u ∧ u Layer.index.val=(i:ℤ))
      (fun u => Rational.Pair u Layer.lower.val (Layer.lowerValue B i)) (thresholdBudget B i) := by
  apply runWithSpec (fun u h => Layer.threshold_path h.1 i h.2)
  rintro w fit u ⟨h,idx⟩
  let W := thresholdOperands B i
  have cap : 257≤w.hi := fit.1
  have wide : max (max 1 i.size) (2*W+1)≤(w.env 0).width := fit.2
  let os : Ops := [.mul 112 Layer.index Layer.index,.const 113 1]
  let c := evalBlock os u
  have src : u 209=(i:ℤ) := idx
  have ok : safeBlock w os u := by
    have oneW : bits (1:ℤ)≤(w.env 0).width := by change 1≤_; omega
    have iW : addressBits i≤(w.env 0).width := (le_max_right ..).trans ((le_max_left ..).trans wide)
    simp [os,Layer.index,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,src,iW,oneW] <;> omega
  have uc : SameOutside ({112,113}:Finset ℕ) u c := evalBlock_frame (by
    simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have x : Rational.Pair c 112 ((i*i:ℕ):ℚ) := by
    constructor
    · rw [Rat.num_natCast]
      simp [c,os,Layer.index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,src]
    · rw [Rat.den_natCast]
      simp [c,os,Layer.index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have wx := UniformPreparedScore.width_of ((i*i:ℕ):ℚ) (le_max_left _ (UniformPreparedScore.wq (gsSq B (Fin.last r))))
  have wy := UniformPreparedScore.width_of (gsSq B (Fin.last r)) (le_max_right (UniformPreparedScore.wq ((i*i:ℕ):ℚ)) _)
  obtain ⟨v,k,go,fee,_⟩ := qbinIn .mul Layer.lower 112 Height.square _ _ W wx wy (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) w ⟨cap,(le_max_right ..).trans wide⟩ c
    ⟨local_literals (uc.mono (by decide : ({112,113}:Finset ℕ)⊆locals 114)) h.base.literals,x,keepPair uc (by decide) (by decide) h.height⟩
  refine ⟨_,_,(Steps.block os ok).seq (go.seq (Steps.skip _ _)),?_⟩
  change k≤74+60*W at fee
  change 2+(k+0)≤2+(74+60*W); omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
