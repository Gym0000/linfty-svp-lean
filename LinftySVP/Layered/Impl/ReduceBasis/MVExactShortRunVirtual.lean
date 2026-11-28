import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunFinalAsk
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunTours

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage Preprocessing FasterSVP.GDD26
open ArrayAudit (facts)
open private projectIn from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunFinalAsk
attribute [local irreducible] C5.slide C5.shortVia C5.query

private theorem headRoom {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let U := (slide (@basicMV) B k).out
    let z := (basicMV (projected (@basicMV) B k)).out
    HeadRoom w U z l.up l.zp l.dst := by
  intro k l U z
  have wu : ∀ i j, bits (U i j) ≤ width (intMatrixRat U) := C5.Widths.int_entry_word U le_rfl
  have wz : ∀ i, bits (z i) ≤ zwidth z := C5.Widths.coeff_word z
  have total : width (intMatrixRat U)+zwidth z+d ≤ (w.env 0).width := (finalData B large ad child fit).head
  have data (i j t) := (Random.bits_mul_le (U i j) (z t)).trans (Nat.add_le_add (wu i j) (wz t))
  obtain ⟨top,dim,dh,_,_⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at top
  have hi : l.work < w.hi := by omega
  have kd : k ≤ d := (SlideOracleV2.half_range large).2.2
  refine ⟨by omega,by omega,by short_layout l,by short_layout l,?_,by short_layout l,
    fun i j => (wu i j).trans (by omega),fun t => (wz t).trans (by omega),fun i j t => (data i j t).trans (by omega),?_⟩
  · have de := l.dataEnd
    change l.data+SlidePort.wordsUsed _+k+2*(m*k) ≤ l.up at de
    change l.data+SlidePort.wordsUsed _+k < w.hi
    have up : l.up ≤ l.work := by short_layout l
    omega
  · intro i n nb
    have each (j' : Fin (d)) : bits (U i j' * first z j') ≤ (width (intMatrixRat U)+zwidth z) := by
      unfold first
      split
      · exact data i j' _
      · rw [mul_zero]; exact Nat.zero_le _
    exact (prefix_bits _ _ each n nb).trans (by omega)

private theorem meterIn {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let r := slide (@basicMV) B k
    let q := C5.query (@basicMV) (projected (@basicMV) B k)
    let old := r.localOps+q.localOps
    let pk := max r.peak q.peak
    let n := measure (@basicMV) B k
    Top.PRule w meterText (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++(meters l (@basicMV) B).flatMap (Meter.args l.fp))
      [field l.fp 12 (old+arithmeticFee n),field l.fp 13 (max pk n)] (meterCost l (@basicMV) B) := by
  intro k l r q old pk n
  obtain ⟨top,dim,dh,_,_⟩ := short_window_room B child high ad w fit
  change l.work+672+100*(m+d+2)^2 ≤ w.hi at top
  have kd : k ≤ d := (SlideOracleV2.half_range large).2.2
  have amount : n ≤ (w.env 0).width := (finalData B large ad child fit).amount
  have one := meters_fit w l (@basicMV) B (by omega) dim dh (show k < w.hi by omega) amount
  have safe : Safe (meterWrites l.fp) ((meters l (@basicMV) B).flatMap (Meter.args l.fp)) := by
    simp only [meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
    all_goals short_meter_bounds l
  obtain ⟨bill,peak⟩ := short_final_ledger B large ad child fit
  have sum : (List.map Meter.amount (meters l (@basicMV) B)).sum = n := measured l (@basicMV) B
  have frame : l.fp+50 < w.hi := by
    have h : l.fp+96 ≤ l.work := l.ask.frameEnd
    nlinarith
  have run := ShortPage.meterFeeP w (meters l (@basicMV) B) l.fp old pk l.high frame one safe
    (by rw [sum]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans amount) peak (by rw [sum]; exact bill)
  rw [sum] at run
  exact run

private theorem finishIn {m d} (B : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible B)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let r := slide (@basicMV) B k
    let H := projected (@basicMV) B k
    Top.PFrag w (seqs (meterText::headTexts)) (finishArea l)
      (WithHistory l (afterAsk (@basicMV) B l low) (r.calls++[SlideHistory.record (@basicMV) H]))
      (WithHistory l (resultWords l (shortVia (@basicMV) B k)) (shortVia (@basicMV) B k).calls)
      (meterCost l (@basicMV) B+(15+SlideHead.stepFee d)) := by
  intro k l r H
  let z := (basicMV H).out
  have top : l.work+672+100*(m+d+2)^2 ≤ w.hi := (short_window_room B child high ad w fit).1
  have head := headLoadsP w l r.out z (headRoom B large ad child high w fit) (by omega)
  have meter := meterIn B large ad child high w fit
  let q := query (@basicMV) H
  let n := measure (@basicMV) B k
  change Top.PRule w meterText (feeWrites l.fp)
    ([reg 3 l.fp,field l.fp 12 (r.localOps+q.localOps),field l.fp 13 (max r.peak q.peak)]++
      (meters l (@basicMV) B).flatMap (Meter.args l.fp))
    [field l.fp 12 (r.localOps+q.localOps+arithmeticFee n),field l.fp 13 (max (max r.peak q.peak) n)]
    (meterCost l (@basicMV) B) at meter
  have path : Top.PRule w (seqs (meterText::headTexts)) (finishArea l) (afterAsk (@basicMV) B l low)
      [coeff l.dst (r.out.mulVec (first z))] (meterCost l (@basicMV) B+(15+SlideHead.stepFee (d))) := by
    apply Top.beginP
    apply Top.advanceP meter
    · slide_read_sources
    · exact Finset.subset_union_left
    apply head.weaken _ (fun _ _ _ _ h => h) Finset.subset_union_right le_rfl
    intro u h
    apply Journal.read h
    short_meter_reads l
  apply recoverPaid (finishPaid (@basicMV) B l low)
  intro u hu
  exact (InstallWindow.ofPFrag path).safety u hu.1

theorem suffixInOfBasic (basic : SlideOracleV2.BasicResources) {m d} (B : Mat m d)
    (large : 4≤d) (ad : SlideOracleV2.Admissible B) (child : ℕ) (high : 257<child)
    (w : Window) (fit : (shortBudget child B).fits w) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    let r := slide (@basicMV) B k
    BasicIn w l.work (projected (@basicMV) B k) →
    ∀ u, WithHistory l (live l low B r) r.calls u → ∃ v j, Steps w (basicSuffix Mapped.basicCode) u v j := by
  intro k l r call u hu
  obtain ⟨v,i,st,_,vpre⟩ := projectIn B large ad child high fit u hu
  obtain ⟨z,j,query,_,_,zpre⟩ := shortFinalAsk basic B large ad child high w fit call v vpre
  obtain ⟨v',n,last,_,_,_⟩ := finishIn B large ad child high w fit z zpre
  exact ⟨v',i+(j+n),SlideLink.steps projectTexts _ (st.seq (query.seq last))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
