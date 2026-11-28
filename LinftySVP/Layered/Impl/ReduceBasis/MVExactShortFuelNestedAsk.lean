import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelKernel
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourAsk

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage
open private SlidePrimalV2.askKernel from LinftySVP.Layered.Impl.ReduceBasis.SlideChosenPrimalV2
open private Kern4.fee_bits from LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy
open private ShortPage.work_add from LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk

theorem shortNestedMem {m d k r} {D : Mat m d} {past : List Query} {H : Mat m r}
    (v : SlideArena.Prefix (past++[SlideHistory.record (@basicMV) H]) (slide (@basicMV) D k).calls) :
    SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D k).calls := by
  rw [SlideShort.model]
  apply List.mem_append_left
  obtain ⟨rest,eq⟩ := v
  rw [←eq]
  simp

private theorem nestedWords {m d r} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (H : Mat m r) (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls)
    (child : ℕ) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    width H ≤ (w.env 0).width ∧ zwidth (basicMV H).out ≤ (w.env 0).width ∧
      (query (@basicMV) H).work.size ≤ (w.env 0).width := by
  let x := m+d+2
  let s := width D+2
  let A := x^197*s
  let W := shortWords m d (width D)
  have hx : 2≤x := by dsimp [x]; omega
  have pos : 1≤A := Nat.mul_pos (pow_pos (by omega) _) (by dsimp [s]; omega)
  obtain ⟨wh,wz,_⟩ := short_query_words D large ad _ hit
  have wh : width H ≤ A := wh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<x) (by decide : 157≤197)))
  change zwidth (basicMV H).out ≤ A at wz
  have scale : 64*A ≤ W := calc
    _ ≤ x^6*(x^197*s) := Nat.mul_le_mul_right A (Nat.pow_le_pow_left hx 6)
    _ = x^(6+197)*s := by rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by omega) (by decide : 6+197≤256))
  have amount : (arithmeticFee (width H+zwidth (basicMV H).out)).size ≤ W :=
    (Kern4.fee_bits _).trans (by omega)
  have both := ShortPage.work_add amount ((shortBasicVisitWords D large ad H hit).2.1)
  have word : W+_+2 ≤ _ := fit.2
  exact ⟨by omega,by omega,((SlideOracle.query_fields (@basicMV) H).2.2.1) ▸ (both.trans (by omega))⟩

/-- Preparation of the actual nested frame, the full basic call with its
borrowed result, and the durable query commit at this history prefix. -/
theorem shortNestedAsk {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d r} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (past : List Query) (H : Mat m r) (dual : Bool)
    (visit : SlideArena.Prefix (past++[SlideHistory.record (@basicMV) H]) (slide (@basicMV) D (half d)).calls)
    (w : Window) (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let c := primalFrame l past r dual (SlideArena.room l past visit)
    let s := SlideOracleV2.basicProvider (basic_of_endpoint rb)
    Top.PFrag w (seqs [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18]) (SlidePrimalV2.writeArea s c H)
      (SlidePrimal.entry c H) (fun v => Known (SlidePrimal.afterAsk (@basicMV) H c) v ∧
        SlideDurable.Packed v (past++[SlideHistory.record (@basicMV) H]) c.desc c.data)
      (26+((query (@basicMV) H).work+SlideOracleV2.extra H+SlideAsk.overhead H (basicMV H).out)+0) := by
  intro l c s
  let rm := SlideArena.room l past visit
  have hit := shortNestedMem visit
  obtain ⟨_,hr,dom⟩ := short_query_shape D large ad _ hit
  have ptr : c.cp=queryBase l past r dual rm := primalFrame_work l past r dual rm
  have top := short_basic_room D child high ad hr past dual rm
  have core := (short_nested_required D large ad child high H hit past dual rm).1
  change queryBase l past r dual rm+64*2^r*(m+r+2)^2 ≤ (shortBudget child D).top at top
  rw [←ptr] at top core
  have call := (shortVisitedBasicIn rb law D large ad H hit c.cp child (by primal_layout c) w fit top core).2
  have room := top.trans ((shortBudget₂_covers child D).fits fit).1
  have area := (SlideOracleV2.basic_heap_bound c.cp m r).trans room
  obtain ⟨_,_,dim⟩ := shortBasicVisitRoom H c.cp
  have basisRoom : c.cp+2*(m*r)<w.hi := by
    obtain ⟨packet,_,_⟩ := shortBasicVisitRoom H c.cp
    have after : c.cp ≤ Mapped.preparedBase (Mapped.frame c.cp m r) r := by
      change c.cp ≤ LLL.limit (BasicPreparation.scratch c.cp m r) m r+2+3*r
      have := SlideMemory.numericalRoom (BasicPreparation.scratch c.cp m r) m r
      dsimp only [BasicPreparation.scratch] at *
      omega
    omega
  have lo : LowFits w SlideShort.low := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨bw,zw,qw⟩ := nestedWords D large ad H hit child w fit
  let q := query (@basicMV) H
  have bill := (Nat.size_le_size (show q.localOps ≤ q.work from Nat.le_add_right ..)).trans qw
  have pk := (Nat.size_le_size (Top.FillPeak.queryGood (@basicMV) H (Top.FillPeak.basicGood H))).trans qw
  obtain ⟨_,ask⟩ := basicAskIn (basic_of_endpoint rb) w c.ask H dom call area SlideShort.low 0 1 2 18 0 0 past.length
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) basisRoom (by primal_layout c) lo qw
    (by simpa only [Nat.zero_add] using bill) (by simpa only [Nat.zero_max] using pk) bw zw
  apply recoverPaid (SlidePrimalV2.askKernel (@basicMV) s H c dom)
  intro u hu
  obtain ⟨v,i,first,_,fr,out⟩ := nestedStartP w c.fp (by primal_layout c) (by primal_layout c) u ⟨hu.1.1,trivial⟩
  let src := [reg 3 c.fp,field c.fp 14 c.rp,field c.fp 15 c.zp,field c.fp 16 past.length]++SlidePrimal.fixed c H
  have pre : Known (SlideAsk.inputs c.ask H SlideShort.low 0 1 2 0 0 past.length) v := by
    apply Journal.read (Journal.record (j := Journal.entry src) (fun _ hit => known_of_mem hu.1 hit) fr out)
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals primal_v2_bounds c
  obtain ⟨z,t,step,_,_,_⟩ := ask v pre
  exact ⟨z,i+(t+0),first.seq (step.seq (Steps.skip w z))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
