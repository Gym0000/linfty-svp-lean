import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrom
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumLoopDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumMotionDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVCollectCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEmptyScanTime

/-! The VEnum tail after CVPP (`fromCurrent`) at its actual count, along the
same run as `from_path`: table clear, seed, the six setup instructions, the
populated loop and the final collect. The model loop work is consumed once;
the remaining linear table and movement terms are exactly those that
`layer_motion_credit` reserves from the upper insertion fold. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel

theorem from_count {m d B t V p s tp vp zp dp tb a} (h : @Frame m d B t V p s tp vp zp dp tb (2^d) a)
    (rk : FasterSVP.GDD26.FullColRank B) (facets : Facets B V) (z : Coeff d) (seedCell : InCell B 1 (t+position B z))
    (vec : CoeffAt a zp z) (ops pk : ℕ) (cash : Ledger a ops pk) (out : ℕ)
    (outReg : a output.val=(out : ℤ)) (separate : tb+(2^d)*(d+1)≤out) :
    Executed.count fromCurrent a ≤ (5+9*2^d)+(20+20*d)+6+
      ((C5.enumerateLoop B V t (2^d) (seedTable z)).work+4+(24+11*d)*2^d)+(6+(19+11*d)*2^d) := by
  let run := enumeration B V t z
  obtain ⟨b,c,e,f,u,clear,seed,init,repeatRun,gather,⟨hb,zB⟩,⟨he,tabE,left,budget⟩,⟨hf,tabF,sizeF,outF⟩,_,_,_,_,_⟩ :=
    from_stages h z vec ops pk cash out outReg separate
  change run.out.size=2^d at sizeF
  have th : 257<tb := by have := h.layout.above; have := h.layout.residual; have := h.ordered; omega
  have clearC := ScanCharge.clear_count tb d (2^d) a th ⟨h.tablePtr,h.input.matrix.columns,h.cap,h.input.literals.1,h.input.literals.2.1⟩
  have seedC := seed_count hb z zB
  have loopC := populated_loop_debit he rk facets z seedCell _ _ left budget tabE
  have collectC := collect_count run.out tb out f tabF (by simpa only [sizeF] using separate) hf.tablePtr outF
    hf.input.matrix.columns (sizeF ▸ hf.cap) hf.input.literals
  rw [sizeF] at collectC
  have initC : Executed.count (block seedBill) c=6 := Executed.block seedBill c (by simp [seedBill,inc,mov,Named.Op.lower])
  have t4 := gather.seq (Physical.skip _)
  have t3 := repeatRun.seq t4
  have t2 := init.seq t3
  have t1 := seed.seq t2
  change Executed.count (.seq Slots.clear (.seq seedCurrent (.seq (block seedBill) (.seq loop (.seq collect .skip))))) a ≤ _
  rw [Executed.seq clear t1,Executed.seq seed t2,Executed.seq init t3,Executed.seq repeatRun t4,
    Executed.seq gather (Physical.skip _),Executed.skip,initC]
  change _ ≤ (C5.enumerateLoop B V t (2^d) (seedTable z)).work+4+(24+11*d)*2^d at loopC
  change _ ≤ 6+(19+11*d)*2^d at collectC
  change _ = 5+9*2^d at clearC
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
