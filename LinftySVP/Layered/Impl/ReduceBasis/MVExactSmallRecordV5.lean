import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallOracleV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def recordWord (i : ℕ) (r : R) := block [.const 140 i,.add 143 14 140,.store 143 r]

private theorem record_word (rp i x : ℕ) (r : R) (free : r.val ≠ 140 ∧ r.val ≠ 143) :
    Rule (recordWord i r) {140,143,rp+i} [reg 14 rp,reg r.val x] [field rp i x] := by
  have addr : ((rp:ℤ)+i).toNat=rp+i := by omega
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v hu hv
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,hu.1,hu.2,hv.1,hv.2,free.1,free.2]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,field,scalar_holds] at h ⊢
    exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,addr]),
      by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,addr,free.1,free.2]⟩

def finishRecordOps : Ops := [.const 141 0,.add 249 14 141,.const 250 1,.add 146 15 141,.add 218 218 216]
private theorem finish_record (rp dst work fee : ℕ) :
    Rule (block finishRecordOps) {141,249,250,146,218}
      [reg 14 rp,reg 15 dst,reg 218 work,reg 216 fee]
      [reg 249 rp,reg 250 1,reg 146 dst,reg 218 (work+fee)] := by
  apply Fragment.uniformBlock (det := by simp [finishRecordOps,Named.Op.lower])
  · intro u v hu hv
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    obtain ⟨a,b,c,e⟩ := hu
    obtain ⟨f,g,h,i⟩ := hv
    simp [finishRecordOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,a,b,c,e,f,g,h,i]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h ⊢
    obtain ⟨a,b,c,e⟩ := h
    exact ⟨evalBlock_frame (by simp [finishRecordOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),
      by simp [finishRecordOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,a,b,c,e]⟩

def smallRecordArgs (rp dst p m d ops fee : ℕ) :=
  [reg 14 rp,reg 15 dst,reg 16 p,reg 17 m,reg 18 d,reg 218 ops,reg 216 fee]
def smallRecordFields (rp dst p m d ops fee : ℕ) :=
  [field rp 0 m,field rp 1 d,field rp 2 p,field rp 3 dst,field rp 4 ops,
    reg 249 rp,reg 250 1,reg 146 dst,reg 218 (ops+fee)]

local macro "record_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "record_sub" : tactic => `(tactic|
  (intro i h; simp [SlideQuery.recordCells] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold smallRecordArgs; record_reads); (· intro i h; simp at h ⊢; omega)))
theorem small_record (rp dst p m d ops fee : ℕ) (hr : 257<rp) :
    PaidRule (code SlideQuery.recordCode) (SlideQuery.recordCells rp)
      (smallRecordArgs rp dst p m d ops fee) (smallRecordFields rp dst p m d ops fee) 20 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (.seq (seqs [recordWord 0 17,recordWord 1 18,recordWord 2 16,recordWord 3 15,recordWord 4 218])
    (block finishRecordOps)) _ _ _
  have words : Rule (seqs [recordWord 0 17,recordWord 1 18,recordWord 2 16,recordWord 3 15,recordWord 4 218])
      ({140,143} ∪ Finset.Ico rp (rp+5)) (smallRecordArgs rp dst p m d ops fee)
      [field rp 0 m,field rp 1 d,field rp 2 p,field rp 3 dst,field rp 4 ops] := by
    apply beginRule
    adv (record_word rp 0 m 17 (by decide))
    adv (record_word rp 1 d 18 (by decide))
    adv (record_word rp 2 p 16 (by decide))
    adv (record_word rp 3 dst 15 (by decide))
    adv (record_word rp 4 ops 218 (by decide))
    exact finishRule (by record_reads)
  apply beginRule
  apply advance words
  · exact fun _ hit => hit
  · record_sub
  apply SlideCount.retain ((finish_record rp dst ops fee).weaken (fun u h => Journal.read h (by
    unfold smallRecordArgs; record_reads)) (fun _ h => h)) (by record_sub)
  intro u v h fr out
  apply Journal.read (Journal.record h fr out)
  unfold smallRecordFields; record_reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
