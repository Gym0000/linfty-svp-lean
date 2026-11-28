import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueMeters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps Mapped FasterSVP.GDD26

theorem glueTransport (w : Window) {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n lim sp : ℕ)
    (bd : GlueTailBounds w B s fp up lim) (within : sp<lim) {u : Memory}
    (h : Charged B s fp up desc n u) (spAt : u 146=(sp:ℤ)) :
    ∃ v k, Steps w transport u v k := by
  let z := (svpPrepared (applyChange B s.out)).out
  let dst := dest fp sp d
  let U := width (intMatrixRat s.out)
  let Z := zwidth z
  obtain ⟨hu,sep,packet,ptrEnd,dim,nonzero,width,count,_⟩ := bd
  change C5.width B+C5.width (applyChange B s.out)+U+Z+d+2 ≤ (w.env 0).width at width
  change fp+2+3*d<w.hi at packet
  obtain ⟨sp',ptr,data⟩ := h.selected
  have samePtr : sp'=sp := by omega
  subst sp'
  have pointer : 257<sp := data.elim (fun bad => (nonzero bad.2).elim) And.left
  have cellWord (i j) : bits (s.out i j) ≤ U := by
    have num := (C5.Widths.entry_of_width (intMatrixRat s.out) le_rfl i j).num
    change bits ((s.out i j : ℚ).num) ≤ U at num
    rwa [Rat.num_intCast] at num
  have prodWord (i j l) : bits (s.out i j*z l) ≤ U+Z :=
    Random.bits_mul_le _ _ |>.trans (Nat.add_le_add (cellWord i j) (C5.Widths.coeff_word z l))
  obtain ⟨lower,target,apart⟩ : answerBase fp ≤ dst ∧ dst+d ≤ preparedBase fp d ∧
    (dst+d ≤ sp ∨ sp+d ≤ dst) := destination
  have hd : 257<dst := by dsimp [answerBase] at lower; omega
  obtain ⟨a,i,go,fa,atOut⟩ := glueDestination w fp sp d (by omega) packet (by omega) u ⟨h.saved.origin,ptr,h.dim⟩
  have headInputs := glueFramed (UniformMappedTransport.headFragment sp d) (w := w) (by
    rintro e ⟨rank,source,zero⟩
    refine ⟨_,_,Steps.block _ ?_⟩
    simp [headOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,rank,source,zero]
    window_close)
  obtain ⟨b,j,init,fb,rank⟩ := headInputs a
    ⟨(fa _ (by decide)).trans h.dim,(fa _ (by decide)).trans ptr,(fa _ (by decide)).trans h.lit.1⟩
  let D := destWrites ∪ ({163,165} : Finset ℕ)
  have ub : SameOutside D u b := (fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)
  have raw : SlideHead.Raw s.out z up sp dst b := by
    refine ⟨(ub _ (by decide)).trans h.dim,rank.1,(ub _ (by decide)).trans h.matrix,rank.2,
      (fb _ (by decide)).trans atOut,hu,data.imp And.left And.left,hd,?_,?_,?_,?_⟩
    · intro i j
      exact (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega)).trans
        (by simpa [SlideWire.changeGrid] using (SlideWire.toPairs _ _ _ h.saved.change j i).num)
    · intro i
      rcases data with ⟨rfl,eq⟩|⟨pos,found⟩
      · simp [z,eq]
      · simp [show sp≠0 by omega]
        exact (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega)).trans (found i)
    · intro i j
      have ix : j.val*d+i.val<d*d := by
        have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at this; have := i.isLt; omega
      simp only [Finset.mem_Ico]; dsimp [answerBase] at lower; omega
    · intro i _; have := i.isLt; simp only [Finset.mem_Ico]; omega
  have room : ShortPage.HeadRoom w s.out z up sp dst := {
    dim := dim, len := dim, matrix := by omega, pointer := pointer, vector := by omega,
    target := target.trans_lt packet, cell := fun i j => (cellWord i j).trans (by omega),
    coeff := fun i => (C5.Widths.coeff_word z i).trans (by omega), product := fun i j l => (prodWord i j l).trans (by omega)
    partialSum := fun i j hj => (ShortPage.prefix_bits _ (U+Z) (fun t => by simpa [first,t.isLt] using prodWord i t t) j hj).trans (by omega) }
  obtain ⟨v,k,head,_,fv,_⟩ := ShortPage.rawHeadP w s.out z room b raw
  have headFree (i : ℕ) (hr : i=44 ∨ i=166 ∨ i=216 ∨ i=251) : i∉SlideHead.area dst d := by
    simp [SlideHead.area,SlideHead.rowCells,SlideHead.arithmeticCells,SlideCount.scratch,
      SlideHead.outer,SlideHead.inner,Port.reg,show ctl=256 from rfl]; omega
  have eq (i : ℕ) (hr : i=44 ∨ i=216 ∨ i=251) : v i=u i :=
    (fv _ (headFree _ (by tauto))).trans (ub _ (by simp [D,destWrites,show ctl=256 from rfl]; omega))
  have zero : v 44=0 := (eq _ (by simp)).trans h.lit.1
  have ops : v 216=((mappedSVP B s).localOps:ℤ) := (eq _ (by simp)).trans h.cash.1
  have kids : v 251=(nested s:ℤ) := (eq _ (by simp)).trans h.saved.children
  have pubOps : addressBits (mappedSVP B s).localOps ≤ _ := count _ (Nat.le_add_right ..)
  have cost : (mappedSVP B s).work=(mappedSVP B s).localOps+nested s := by simp only [fields,Run.work,nested]
  have pubKids := count (nested s) (by omega)
  change addressBits (nested s) ≤ _ at pubKids
  have destW : addressBits (dest fp sp d) ≤ (w.env 0).width := Top.abBelow ((Nat.le_add_right dst d).trans_lt (target.trans_lt packet))
  have last := Steps.block (w := w) (m := v) publishOps (by
    simp [publishOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,zero,((fv _ (headFree _ (by simp))).trans ((fb _ (by decide)).trans atOut)),ops,kids]
    window_close)
  let e := evalBlock publishOps v
  have textEq : Grid.Link.Equiv (.seq destCode (.seq (block headOps) (.seq SlideHead.code (.seq (block publishOps) .skip)))) transport := by
    intro pc
    simp only [destCode,transport,seqs,List.foldr_cons,List.foldr_nil,Grid.Link.fragment_seq,
      Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,List.append_nil,List.append_assoc,Nat.add_zero,Nat.add_assoc]
  exact ⟨e,_,Grid.Link.steps textEq (go.seq (init.seq (head.seq (last.seq (Steps.skip w e)))))⟩

theorem glueTailIn (w : Window) {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n limit : ℕ)
    (bd : GlueTailBounds w B s fp up limit) :
    WindowRun w UniformMappedTail.code (UniformMappedTail.Input B s fp up desc n limit) (fun _ => True) := by
  intro u pre
  obtain ⟨sp,within,ptr⟩ := pre.2
  obtain ⟨v,_,meters,ready,atPtr⟩ := glueTailMeters w B s fp up desc n limit sp bd within u ⟨pre.1,ptr⟩
  obtain ⟨z,_,last⟩ := glueTransport w B s fp up desc n limit sp bd within ready atPtr
  exact ⟨z,_,SlideLink.steps [joinCost,measure] _ (meters.seq (last.seq (Steps.skip w z))),trivial⟩

theorem glueFinish (R : UniformPreparedResources) (tail : UniformPreparedSpec.Endpoint R)
    {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {w : Window} (fit : (reserveStar.budget p B).fits w) :
    let l := visitExit p B d (reserveTop p B)
    let s := conditioner B
    let q := exitFrame l m d
    let limit := preparedPointerLimit q (applyChange B s.out)
    WindowRun w UniformMappedTail.code (UniformMappedTail.Input B s q (p+2*m*d+96) l.directory s.calls.length limit)
      (fun _ => True) := by
  intro l s q limit
  exact glueTailIn w B s q _ l.directory s.calls.length limit (glueTailBounds R tail p B hp ad fit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
