import LinftySVP.Layered.Impl.ReduceBasis.MVEnumBody
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFromFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPFeeV2

/-! One complete VEnum call (`Enum.body`: addresses, CVPP and the table
phase), along the same run as `Enum.body_path`, at its actual count: the CVP
work and the model loop work, plus linear table and movement terms in `2^d`
that the upper layer's insertion fold reserves (`layer_motion_credit`). -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def extraFee (d : ℕ) := (13+5*d)+((5+9*2^d)+(20+20*d)+6+4+(24+11*d)*2^d+(6+(19+11*d)*2^d))

theorem body_count {m d B t V p s tp vp zp a} (price : @Face.Input m d B t V p s tp vp a)
    (layout : Walk.Arrangement B V p s tp vp zp (zp+d)) (arenaIn : a arena.val=(zp : ℤ)) (ops pk : ℕ)
    (cash : Ledger a ops pk) (rk : FasterSVP.GDD26.FullColRank B) (facets : Facets B V) :
    Executed.count body a ≤ (C5.cvp B V t).work+
      (C5.enumerateLoop B V t (2^d) (seedTable (C5.cvp B V t).out)).work+extraFee d := by
  let dst := valuesBase zp m d (2^d)
  let dp := zp+d+2*m
  let tb := firstSlot zp m d
  let n := 2^d
  obtain ⟨b,enter,ab,h,xp,optr⟩ := addresses_path price layout arenaIn
  obtain ⟨b₁,buf,ab₁,_,_,_⟩ := array_buffers a zp m d arenaIn price.matrix.height price.matrix.columns price.literals
  have hb₁ := CVP.keep_input price ab₁ (by decide) (by decide)
  obtain ⟨c₁,pow,_,_⟩ := powerTwo_path rank slots d b₁ hb₁.matrix.columns hb₁.literals (by decide) (by decide)
  have powC := powerTwo_count rank slots d b₁ hb₁.matrix.columns hb₁.literals (by decide) (by decide)
  have bufC := Executed.straight_bound buf (k := 4) (by rfl)
  let os : Ops := [.add table trial rank,.add addr rank one,.mul addr slots addr,.add output table addr]
  have set := Physical.blockRun os c₁ (by simp [os,Named.Op.lower])
  have addrC : Executed.count addresses a ≤ 13+5*d := by
    have t2 := set.seq (Physical.skip _)
    have t1 := pow.seq t2
    change Executed.count (.seq buffers (.seq (powerTwo rank slots) (.seq (block os) .skip))) a ≤ _
    rw [Executed.seq buf t1,Executed.seq pow t2,Executed.seq set (Physical.skip _),Executed.skip,
      Executed.block os c₁ (by simp [os,Named.Op.lower])]
    change _+(_+(4+0)) ≤ _
    omega
  have cashB := cash.keep ab (by decide) (by decide)
  obtain ⟨c,cv,bc,z,paid,prices⟩ := CVP.body_path h.input layout h.currentPtr xp ops pk cashB
  have cvC := CVP.body_count h.input layout h.currentPtr xp ops pk cashB
  have reg (q : R) (free : q.val∉CVP.regs) := bc q.val (by
    have high := layout.above; have := q.isLt; simp [CVP.writes,words,free]; omega)
  have hc : Frame B t V p s tp vp zp dp tb n c := ⟨prices,h.layout,h.ordered,(reg current (by decide)).trans h.currentPtr,
    (reg trial (by decide)).trans h.trialPtr,(reg table (by decide)).trans h.tablePtr,(reg slots (by decide)).trans h.cap⟩
  have sep : tb+(2^d)*(d+1)≤dst := by dsimp [dst,valuesBase,tb,n]; omega
  obtain ⟨u,run,_⟩ := from_path hc (C5.cvp B V t).out z _ _ paid dst ((reg output (by decide)).trans optr) sep
  have fromC := from_count hc rk facets (C5.cvp B V t).out (C5.cvp_cell rk facets t) z _ _ paid dst
    ((reg output (by decide)).trans optr) sep
  have t2 := run.seq (Physical.skip _)
  have t1 := cv.seq t2
  change Executed.count (.seq addresses (.seq CVP.body (.seq fromCurrent .skip))) a ≤ _
  rw [Executed.seq enter t1,Executed.seq cv t2,Executed.seq run (Physical.skip _),Executed.skip]
  unfold extraFee
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
