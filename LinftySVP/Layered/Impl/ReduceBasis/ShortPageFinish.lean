import LinftySVP.Layered.Impl.ReduceBasis.ShortPageHead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideShort
attribute [local irreducible] C5.rounds C5.slide C5.shortVia C5.query

theorem head_room {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let U := (C5.slide (@exactMV) B k).out
    let z := (exactMV (projected (@exactMV) B k)).out
    ∀ w, (Placements.pageBudget a fp 0).fits w → HeadRoom w U z l.up l.zp l.dst := by
  intro B k l U z w fit
  let x := C5.Widths.scale a
  have hx : 2 ≤ x := C5.Widths.two a
  have hn : a.n ≤ x := C5.Widths.dimension a
  have wu : ∀ i j, bits (U i j) ≤ x^530 := C5.Widths.int_entry_word U (returned_widths reach j large).2.2
  have wz : ∀ i, bits (z i) ≤ x^618 := fun i => (C5.Widths.coeff_word z i).trans (suffix_widths reach j large).2.1
  have total : x^530+x^618+a.n ≤ (w.env 0).width := by
    apply (C5.Widths.std (k := 630) _ (by decide)).trans (std_in_page fit)
    change x^530+x^618+a.n ≤ x^630
    c5_matrix_bound hx
  have data (i j t) := (Random.bits_mul_le (U i j) (z t)).trans (Nat.add_le_add (wu i j) (wz t))
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have hi : l.work < w.hi := by nlinarith
  have dim : a.n < w.hi := by nlinarith
  have kd : k ≤ a.n-j.val := (block_range large).2.2
  refine ⟨by omega,by omega,by short_layout l,by short_layout l,?_,by short_layout l,
    fun i j => (wu i j).trans (by omega),fun t => (wz t).trans (by omega),fun i j t => (data i j t).trans (by omega),?_⟩
  · have de := l.dataEnd
    change l.data+SlidePort.wordsUsed _+k+2*(a.n*k) ≤ l.up at de
    change l.data+SlidePort.wordsUsed _+k < w.hi
    have up : l.up ≤ l.work := by short_layout l
    omega
  · intro i n nb
    have each (j' : Fin (a.n-j.val)) : bits (U i j' * first z j') ≤ x^530+x^618 := by
      unfold first
      split
      · exact data i j' _
      · rw [mul_zero]; exact Nat.zero_le _
    exact (prefix_bits _ _ each n nb).trans (by omega)

theorem finish_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let r := C5.slide (@exactMV) B k
    let H := projected (@exactMV) B k
    ∀ w, (Placements.pageBudget a fp 0).fits w →
      Top.PFrag w (seqs (meterText::headTexts)) (finishArea l)
        (WithHistory l (afterAsk (@exactMV) B l low) (r.calls++[SlideHistory.record (@exactMV) H]))
        (WithHistory l (resultWords l (shortVia (@exactMV) B k)) (shortVia (@exactMV) B k).calls)
        (meterCost l (@exactMV) B+(15+SlideHead.stepFee (a.n-j.val))) := by
  intro B k l r H w fit
  let z := (exactMV H).out
  have top := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at top
  have hi : l.work < w.hi := by
    have : 0 < 100*(a.n+2)^2 := by positivity
    omega
  have head := headLoadsP w l r.out z (head_room reach j large fp high w fit) hi
  have meter := meter_page reach j large fp high w fit
  let q := query (@exactMV) H
  let n := measure (@exactMV) B k
  change Top.PRule w meterText (feeWrites l.fp)
    ([reg 3 l.fp,field l.fp 12 (r.localOps+q.localOps),field l.fp 13 (max r.peak q.peak)]++
      (meters l (@exactMV) B).flatMap (Meter.args l.fp))
    [field l.fp 12 (r.localOps+q.localOps+arithmeticFee n),field l.fp 13 (max (max r.peak q.peak) n)]
    (meterCost l (@exactMV) B) at meter
  have path : Top.PRule w (seqs (meterText::headTexts)) (finishArea l) (afterAsk (@exactMV) B l low)
      [coeff l.dst (r.out.mulVec (first z))] (meterCost l (@exactMV) B+(15+SlideHead.stepFee (a.n-j.val))) := by
    apply Top.beginP
    apply Top.advanceP meter
    · slide_read_sources
    · exact Finset.subset_union_left
    apply head.weaken _ (fun _ _ _ _ h => h) Finset.subset_union_right le_rfl
    intro u h
    apply Journal.read h
    short_meter_reads l
  apply recoverPaid (finishPaid (@exactMV) B l low)
  intro u hu
  exact (InstallWindow.ofPFrag path).safety u hu.1

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
