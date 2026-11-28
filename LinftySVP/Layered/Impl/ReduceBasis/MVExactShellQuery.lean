import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellBasic
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueControls

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private record_word finish_record from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallRecordV5
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

private theorem recordWordIn (w : Window) (rp i n : ℕ) (r : R) (free : r.val≠140 ∧ r.val≠143)
    (hr : 257<rp) (room : rp+i<w.hi) (width : n.size≤(w.env 0).width) :
    Top.PRule w (recordWord i r) {140,143,rp+i} [reg 14 rp,reg r.val n] [field rp i n] 3 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (record_word rp i n r free) rfl)
  intro u h
  have value : addressBits n ≤ (w.env 0).width := width
  refine ⟨_,_,Steps.block _ ?_⟩
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,((scalar_holds ..).mp h.1),((scalar_holds ..).mp h.2.1),(by omega),free.1,free.2]
  window_close

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold smallRecordArgs; glue_read_fields); (· intro i h; simp at *; omega)))
private theorem recordIn (w : Window) (rp dst p m d ops fee : ℕ) (hr : 257<rp) (endAt : rp+5<w.hi)
    (hd : dst<w.hi) (hp : p<w.hi) (hm : m<w.hi) (dn : d<w.hi)
    (opW : ops.size≤(w.env 0).width) (fw : fee.size≤(w.env 0).width) :
    Top.PRule w (code SlideQuery.recordCode) (SlideQuery.recordCells rp)
      (smallRecordArgs rp dst p m d ops fee) (smallRecordFields rp dst p m d ops fee) 20 := by
  apply ShortPage.recoverPaid (small_record rp dst p m d ops fee hr)
  have first : Top.PRule w (seqs [recordWord 0 17,recordWord 1 18,recordWord 2 16,recordWord 3 15,recordWord 4 218])
      ({140,143} ∪ Finset.Ico rp (rp+5)) (smallRecordArgs rp dst p m d ops fee) [] 15 := by
    apply Top.beginP
    refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+0))))) ?_ (by decide)
    adv (recordWordIn w rp 0 m 17 (by decide) hr (by omega) (Top.abBelow hm))
    adv (recordWordIn w rp 1 d 18 (by decide) hr (by omega) (Top.abBelow dn))
    adv (recordWordIn w rp 2 p 16 (by decide) hr (by omega) (Top.abBelow hp))
    adv (recordWordIn w rp 3 dst 15 (by decide) hr (by omega) (Top.abBelow hd))
    adv (recordWordIn w rp 4 ops 218 (by decide) hr (by omega) opW)
    exact Top.finishP (by slide_read_sources)
  intro u h
  obtain ⟨v,k,st,_,fr,_⟩ := first u h
  have need : Known [reg 14 rp,reg 15 dst,reg 218 ops,reg 216 fee] v := by
    apply transport _ fr (known_of_subset _ h)
    · simp only [safe_cons,safe_nil,and_true,reg,park_scalar]; simp; omega
    · intro x hx; simp [smallRecordArgs] at hx ⊢; tauto
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at need
  obtain ⟨a,b,c,e⟩ := need
  have xw : addressBits ops ≤ (w.env 0).width := opW
  have yw : addressBits fee ≤ (w.env 0).width := fw
  have tail : safeBlock w finishRecordOps v := by
    simp [finishRecordOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,a,b,c,e]
    window_close
  exact ⟨_,_,st.seq (Steps.block _ tail)⟩

private theorem copyIn {m d} (w : Window) (D : Mat m d) (z : Coeff d) (p dst : ℕ)
    (hd : 257<dst) (gap : dst+d≤p) (mh : m<w.hi) (dh : d<w.hi)
    (last : (Mapped.basicArea p m d).hi ≤ w.hi) (ph : p<w.hi)
    (vec : ∀ i, bits (z i)≤(w.env 0).width) :
    Top.PFrag w (code SlideQuery.copyCode) (smallCopyWrites dst d)
      (fun u => Known (returnRegisters dst p m d) u ∧ (SlideMemory.basis p D).Holds u ∧
        SlideOracle.Borrow (Mapped.basicArea p m d) d u ∧ SlideOracle.answer u d=z)
      (Known (matrixArgs D p++[reg 170 dst,coeff dst z,reg 216 0])) (9+SlideMeasure.cost d 6) := by
  apply ShortPage.recoverPaid (copy_from_borrow D z p dst hd gap)
  rintro u ⟨regs,_,borrow,ans⟩
  have source : ∃ sp : ℕ, u 146=(sp:ℤ) ∧ CoeffAt u sp z ∧ (sp=0 ∨ dst+d ≤ sp) ∧ (sp=0 ∨ sp+d≤w.hi) := by
    rcases borrow with zero|⟨sp,ptr,pos,lo,hi⟩
    · refine ⟨0,zero,Or.inl ⟨rfl,?_⟩,Or.inl rfl,Or.inl rfl⟩
      rw [←ans]; funext i; simp [SlideOracle.answer,zero]
    · have a := Mapped.basic_heap (p := p) (m := m) (d := d)
      refine ⟨sp,ptr,Or.inr ⟨by change 257<sp; omega,?_⟩,Or.inr (by omega),Or.inr (hi.trans last)⟩
      intro i
      simpa [SlideOracle.answer,ptr,show sp≠0 by omega] using congrFun ans i
  obtain ⟨sp,ptr,data,sep,endAt⟩ := source
  have setup := ShortPage.recoverPaid (small_copy_setup p dst m d) (w := w) (fun a needs => by
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at needs
    obtain ⟨de,pa,ma,da⟩ := needs
    let os : Ops := [.const 44 0,.const 45 1,.const 46 2,.add 160 17 44,.add 161 18 44,.add 162 18 18,
      .add 164 16 44,.add 170 15 44,.const 216 0]
    refine ⟨_,_,Steps.block os ?_⟩
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,de,pa,ma,da]
    window_close)
  obtain ⟨v,k,st,_,fr,out⟩ := setup u regs
  simp only [copyReturnRegs,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at out
  obtain ⟨z₀,z₁,_,_,rank,_,_,dstP,_⟩ := out
  have kept : CoeffAt v sp z := by
    rcases data with zero|⟨high,words⟩
    · exact Or.inl zero
    · exact Or.inr ⟨high,fun i => (fr _ (by simp [SlideQuery.setupCells]; omega)).trans (words i)⟩
  obtain ⟨y,i,rest,_⟩ := Top.fillBorrowCopyP w z sp dst hd sep (by omega) endAt vec v
    ⟨⟨(fr 146 (by decide)).trans ptr,dstP,kept⟩,rank,z₀,z₁⟩
  exact ⟨y,k+i,st.seq rest⟩

local macro "after_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [smallCopyWrites,SlideQuery.setupCells,MV.cursors,SlideQuery.copyWrites,
    numericalBank,RegisterBounds.holes,SlideQuery.recordCells,Face.bankArea,show ctl=256 from rfl] at * <;> omega))
local macro "after_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; after_bounds)
    | (apply parkCoeff; intro i lo hi; after_bounds)
    | (apply park_plane; intro i lo hi; after_bounds)))

theorem shellQueryIn {m d} (w : Window) (D : Mat m d) (fp rp p : ℕ) (hr : 257<rp) (gap : rp+5+d≤p)
    (mh : m<w.hi) (dh : d<w.hi) (ph : p<w.hi) (endAt : p+2*(m*d)<w.hi) (last : (Mapped.basicArea p m d).hi≤w.hi)
    (cost : (query (@basicMV) D).work.size ≤ (w.env 0).width)
    (dw : width D≤(w.env 0).width) (zw : zwidth (basicMV D).out≤(w.env 0).width) :
    let q := basicMV D
    Top.PFrag w (code (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode)))
      (queryAfterWrites rp d) (fun u => Known (afterBasicArgs D fp rp p) u ∧ SlideOracle.Borrow (Mapped.basicArea p m d) d u ∧
        SlideOracle.answer u d=q.out) (Known (recordedArgs D fp rp p)) (SlideQuery.overhead D q.out) := by
  intro q
  let dst := rp+5
  let n := width D+zwidth q.out
  let hold := physicalCallWords fp rp dst p m d++[reg 218 q.work,reg 217 q.peak]
  let copied := matrixArgs D p++[reg 170 dst,coeff dst q.out,reg 216 0]
  let M := Known (copied++hold)
  let src := afterBasicArgs D fp rp p
  let P (u : Memory) := Known src u ∧ SlideOracle.Borrow (Mapped.basicArea p m d) d u ∧ SlideOracle.answer u d=q.out
  have hd : 257<dst := by dsimp [dst]; omega
  have total : (query (@basicMV) D).work=arithmeticFee n+q.work := (SlideOracle.query_fields (@basicMV) D).2.2.1
  have room {b : ℕ} (h : b≤(query (@basicMV) D).work) := (Nat.size_le_size h).trans cost
  have wo : q.work.size ≤ (w.env 0).width := room (by omega)
  have wf : (arithmeticFee n).size ≤ (w.env 0).width := room (by omega)
  have wp := (Nat.size_le_size (Top.FillPeak.basicGood D)).trans wo
  have wn : n.size ≤ (w.env 0).width := (Nat.size_le_size (Top.FillPeak.arithmeticGood n ())).trans wf
  have wz := (Nat.size_le_size (Nat.le_add_left (zwidth q.out) (width D))).trans wn
  have wb := (Nat.size_le_size (Nat.le_add_right (width D) (zwidth q.out))).trans wn
  have vw (i : Fin d) : bits (q.out i) ≤ (w.env 0).width := (C5.Widths.coeff_word _ i).trans zw
  have first : Top.PFrag w (code SlideQuery.copyCode) (queryAfterWrites rp d) P M (9+SlideMeasure.cost d 6) := by
    apply (copyIn w D q.out p dst hd gap mh dh last ph vw).weaken (inc :=
      Finset.subset_union_left.trans Finset.subset_union_left) (le := le_rfl)
    · exact fun _ h => and_assoc.mp ⟨queryCopyInput D fp rp p h.1,h.2⟩
    · intro u v h fr out
      exact (known_append ..).mpr ⟨out,queryCopyRetain D fp rp p hr gap h.1 fr⟩
  apply first.seq
  have wide := C5.Widths.entry_of_width D dw
  have go := Top.fillQueryMeterRuleP w D q.out p dst q.peak (by omega) hd endAt.le (by omega) mh dh wb wz wn wf wp
    (fun i j => ⟨(wide i j).num,(wide i j).den⟩) vw
  have charge := Kern2.paidP (small_charge_frame D q.out p dst q.peak (by omega) hd) (w := w) (fun u h => by
    obtain ⟨v,k,st,_⟩ := go u h
    exact ⟨v,k,st⟩)
  apply Top.beginP
  apply Top.advanceP charge
  · dsimp only [M,copied,hold,physicalCallWords]; after_reads
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply (recordIn w rp dst p m d q.work (arithmeticFee n) hr (by omega) (by omega) ph mh dh wo wf).weaken
    (inc := Finset.subset_union_right) (le := le_rfl) _ (fun u v h fr out => ?_)
  · intro u h; apply Journal.read h
    dsimp only [smallRecordArgs,copied,hold,physicalCallWords,n]; after_reads
  · dsimp only [recordedArgs]
    have fields := SlideOracle.query_fields (@basicMV) D
    rw [fields.1,fields.2.2.1,fields.2.2.2, Nat.add_comm (arithmeticFee _) (basicMV D).work]
    rw [show (query (@basicMV) D).localOps=arithmeticFee (width D+zwidth (basicMV D).out) from by unfold C5.query; rfl]
    apply Journal.read (Journal.record h fr out)
    dsimp only [copied,hold,physicalCallWords,smallRecordFields,n,dst,q,matrixArgs,literals]
    simp only [List.cons_append,List.nil_append]
    after_reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
