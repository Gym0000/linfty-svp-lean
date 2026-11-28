import LinftySVP.Layered.Impl.ReduceBasis.MVWalkIteration
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkPrepareCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorTransformDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVPickDebitV2

/-! One walk iteration at its actual count, along the same run as
`iteration_path`: residual and its meter, the face scan (paid by the face
model work, plus eight steps on an empty facet list), both coefficient meters,
the scale bit length, the charge, the strict test and the scaled update. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem again_count {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (v : ℚ × Coeff d) (vec : CoeffAt a zp z) (winner : Face.Selected v a)
    (borrow : Face.Borrow vp d V.length a) (k : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ)) :
    Executed.count again a ≤ 10+17*d := by
  obtain ⟨ptr,addr,rep⟩ := winner.vector
  have hi := h.layout.above
  obtain ⟨b,update,ab,_⟩ := subScaled_path current Face.winner scale zp ptr z v.2 n a hi
    (by decide) (by decide) (by decide) h.currentPtr addr h.scaleVal h.matrix.columns h.literals vec rep
    (borrow.safe addr h.layout.facets)
  have sc := subScaled_count current Face.winner scale (p := zp) (d := d) (a := a) hi (by decide)
    h.currentPtr h.matrix.columns h.literals
  have reg (r : R) (rh : 120≤r.val) := outside_cursor hi ab r rh
  have b177 := (reg remaining (by decide)).trans left
  have b45 := (vector_literals hi ab h.literals).2.1
  let c := b.update 177 (k : ℤ)
  have tick : Physical (op (dec remaining)) b c := by
    change b 177=((k+1 : ℕ) : ℤ) at b177
    simpa [c,op,dec,remaining,one,Named.Op.lower,bank,Op.eval,b177,b45] using
      Physical.instruction (dec remaining) b (by simp [dec,Named.Op.lower])
  have branch : ∃ u, Physical (.ifPos remaining .skip (op (inc ledger))) c u ∧
      Executed.count (.ifPos remaining .skip (op (inc ledger))) c ≤ 4 := by
    by_cases on : 0 < c remaining.val
    · refine ⟨c,Physical.yes on (Physical.skip c),?_⟩
      rw [Executed.yes on (Physical.skip c),Executed.skip]; omega
    · have bump : Physical (op (inc ledger)) c ((inc ledger).lower bank 0 |>.eval c false) :=
        Physical.instruction _ _ (by simp [inc,Named.Op.lower])
      refine ⟨_,Physical.no on bump,?_⟩
      rw [Executed.no on bump,Executed.atom _ c (by simp [inc,Named.Op.lower])]
  obtain ⟨u,br,bc4⟩ := branch
  have one : Executed.count (op (dec remaining)) b=1 := Executed.atom _ b (by simp [dec,Named.Op.lower])
  have tail := br.seq (Physical.skip _)
  have tt := tick.seq tail
  change Executed.count (.seq (subScaled current Face.winner scale) (.seq (op (dec remaining))
    (.seq (.ifPos remaining .skip (op (inc ledger))) .skip))) a ≤ _
  rw [Executed.seq update tt,Executed.seq tick tail,Executed.seq br (Physical.skip _),Executed.skip,one]
  omega

theorem bill_count {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (v : ℚ × Coeff d) (sel : Face.Selected v a) (vec : CoeffAt a zp z) :
    Executed.count (seqs billParts) a ≤
      SlideMemory.vectorFee d (zwidth z)+SlideMemory.vectorFee d (zwidth v.2)+(26+5*n.size) := by
  obtain ⟨ptr,wp,wv⟩ := sel.vector
  obtain ⟨b,first,ab,_⟩ := coeffWidth_path current 140 zp z a (by decide) (by decide)
    (by decide) (by decide) h.literals h.matrix.columns h.currentPtr vec
  have c₁ := coeffWidth_count current 140 zp z a (by decide) (by decide)
    (by decide) (by decide) h.literals h.matrix.columns h.currentPtr vec
  have litB := local_literals (ab.mono (show insert 140 (locals 67)⊆locals 141 by decide)) h.literals
  obtain ⟨c,second,bc,_⟩ := coeffWidth_path Face.winner 141 ptr v.2 b (by decide) (by decide)
    (by decide) (by decide) litB ((ab _ (by decide)).trans h.matrix.columns) ((ab _ (by decide)).trans wp)
    (wv.keep (by decide : 256≤257) (ab.mono (by decide)))
  have c₂ := coeffWidth_count Face.winner 141 ptr v.2 b (by decide) (by decide)
    (by decide) (by decide) litB ((ab _ (by decide)).trans h.matrix.columns) ((ab _ (by decide)).trans wp)
    (wv.keep (by decide : 256≤257) (ab.mono (by decide)))
  have litC := local_literals (bc.mono (show insert 141 (locals 67)⊆locals 142 by decide)) litB
  obtain ⟨e,bits,_,_⟩ := bitLength_path scale 142 c litC
  let three : Finset ℕ := locals 67 ∪ {140,141,142}
  have ac : SameOutside three a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have nC := (ac scale.val (by decide)).trans h.scaleVal
  have c₃ := Executed.paid (SlideMeasure.bitMeter scale 142 (n : ℤ)) (show Literals c ∧ c scale.val=(n : ℤ) from ⟨litC,nC⟩)
  obtain ⟨_,rest,c₄⟩ := straight_count (t := seqs [block [.add widthArg wb wt,.add widthArg widthArg 140,
    .add widthArg widthArg 141,.add widthArg widthArg 142],charge,block [mov 142 scale,.const 143 1]]) (n := 17) rfl e
  change Executed.count (bitLength scale 142) c ≤ 9+5*(n : ℤ).natAbs.size at c₃
  simp only [Int.natAbs_natCast] at c₃
  have br := bits.seq rest
  change Executed.count (.seq (coeffWidth current 140) (.seq (coeffWidth Face.winner 141) (.seq (bitLength scale 142)
    (seqs [block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,.add widthArg widthArg 142],
      charge,block [mov 142 scale,.const 143 1]])))) a ≤ _
  rw [Executed.seq first (second.seq br),Executed.seq second br,Executed.seq bits rest]
  omega

theorem iteration_count {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (vec : CoeffAt a zp z) (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ))
    (cash : Ledger a ops pk) (L : ℕ) (wb : width B≤L) (wz : zwidth z≤L) (wtt : ∀ i, Rational.Width (t i) L) :
    let r := choice B t V z
    Executed.count iteration a ≤ residualTime m d L+1+pointTime m (pwidth (t+position B z))+
      (r.work+(if V=[] then 8 else 0))+
      (SlideMemory.vectorFee d (zwidth z)+SlideMemory.vectorFee d (zwidth r.out.2)+(26+5*n.size))+(14+17*d) := by
  intro r
  have hi := h.layout.above
  have hx := h.layout.residual
  have hxp : 257<xp := by omega
  obtain ⟨b0,prep,ab0,prices,_⟩ := prepare_face h z vec
  have pc := prepare_count h z vec L wb wz wtt
  have ready := cash.keep ab0
    (by simp [residualWrites,residualRegs,locals,words,ledger,show ctl=256 from rfl]; omega)
    (by simp [residualWrites,residualRegs,locals,words,peak,show ctl=256 from rfl]; omega)
  obtain ⟨e0,faceRun,_,_,_⟩ := Face.body_path B (t+position B z) V prices ops pk ready
  have fc := Face.body_debit B (t+position B z) V prices ops pk ready
  obtain ⟨b,face,ab,source,zb,sel,borrow,bill⟩ := face_path h z vec ops pk cash
  have whole := Physical.append (xs := beforeFace) (ys := [Face.body]) prep (faceRun.seq (Physical.skip _))
  obtain rfl : b=e0 := Physical.same face whole
  have faceC : Executed.count (seqs faceParts) a=Executed.count (seqs beforeFace) a+Executed.count Face.body b0 := by
    have split := Executed.append_count (xs := beforeFace) (ys := [Face.body]) prep (faceRun.seq (Physical.skip _))
    have last : Executed.count (seqs [Face.body]) b0=Executed.count Face.body b0 := by
      change Executed.count (.seq Face.body .skip) b0=_
      rw [Executed.seq faceRun (Physical.skip _),Executed.skip,Nat.add_zero]
    rw [last] at split
    exact split
  have hb := h.keep (ab.mono (Finset.union_subset_union (by decide) Finset.subset_union_right))
  have bleft := (ab remaining.val (by simp [faceWrites,residualRegs,Face.writes,billWrites,locals,words,remaining,show ctl=256 from rfl]; omega)).trans left
  obtain ⟨c,budget,bc,sq,paid⟩ := bill_path hb (t+position B z) z r.out sel zb source.pointWidth _ _ bill
  have billC := bill_count hb z r.out sel zb
  have push {W : Finset ℕ} (s : W⊆iterationRegs) : W⊆iterationWrites m d zp xp := s.trans Finset.subset_union_left
  have hc := hb.keep (bc.mono (push (by decide)))
  have selC := sel.keep bc (by decide) (by decide) (by decide) (by decide)
  have borC := borrow.keep bc (by decide)
  have vecC := zb.keep (by decide : 256≤257) (bc.mono (by decide))
  let os : Ops := [.mul addr 142 (Face.ratio+1),.mul aux Face.ratio (142+1),.sub flag aux addr]
  let e := evalBlock os c
  obtain ⟨_,test,ce⟩ := qlt_path (a := 142) (b := Face.ratio) sq selC.ratioVal
    (by decide) (by decide) (by decide) (by decide)
  have he := hc.keep (ce.mono (push (by decide)))
  have sE := selC.keep ce (by decide) (by decide) (by decide) (by decide)
  have be := borC.keep ce (by decide)
  have zE := vecC.keep (by decide : 256≤257) (ce.mono (by decide))
  have cashE := paid.keep ce (by decide) (by decide)
  have remE := (ce remaining.val (by decide)).trans ((bc remaining.val (by decide)).trans bleft)
  have testC : ∃ u, Physical (.ifPos flag again (op (.const remaining 0))) e u ∧
      Executed.count (.ifPos flag again (op (.const remaining 0))) e ≤ 11+17*d := by
    by_cases on : 0 < e flag.val
    · obtain ⟨u,go,_⟩ := again_path he z r.out zE sE be k _ _ remE cashE
      have agc := again_count he z r.out zE sE be k remE
      change Executed.count again e ≤ 10+17*d at agc
      refine ⟨u,Physical.yes on go,?_⟩
      rw [Executed.yes on go]; omega
    · have stop : Physical (op (.const remaining 0)) e (e.update 177 0) :=
        Physical.instruction _ _ (by simp [Named.Op.lower])
      refine ⟨_,Physical.no on stop,?_⟩
      rw [Executed.no on stop,Executed.atom _ e (by simp [Named.Op.lower])]; omega
  obtain ⟨u,branch,tc⟩ := testC
  have prefixPath := Physical.append (xs := faceParts) (ys := billParts) face budget
  have endPart := (test.seq branch).seq (Physical.skip _)
  have lastC : Executed.count (seqs [testCode]) c=3+Executed.count (.ifPos flag again (op (.const remaining 0))) e := by
    change Executed.count (.seq (.seq (block os) (.ifPos flag again (op (.const remaining 0)))) .skip) c=_
    rw [Executed.seq (test.seq branch) (Physical.skip _),Executed.skip,Executed.seq test branch,
      Executed.block os c (by simp [os,Named.Op.lower])]
    rfl
  change Executed.count (seqs ((faceParts++billParts)++[testCode])) a ≤ _
  rw [Executed.append_count (xs := faceParts++billParts) (ys := [testCode]) prefixPath endPart,
    Executed.append_count (xs := faceParts) (ys := billParts) face budget,faceC,lastC]
  change Executed.count Face.body b0 ≤ r.work+(if V=[] then 8 else 0) at fc
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
