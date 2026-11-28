import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelKernel
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBankTrace
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelConsumer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage

theorem shortFinalBasicIn {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    BasicIn w l.work (projected (@basicMV) D (half d)) := by
  intro l
  let k := half d
  let H := projected (@basicMV) D k
  have hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D k).calls := by
    rw [SlideShort.model]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have bound : l.work+672+100*(m+d+2)^2+64*2^k*(m+d+2)^2  ≤  _ := short_layout_room D child high ad
  have kd : k ≤ d := (SlideOracleV2.half_range large).2.2
  have room : 64*2^k*(m+k+2)^2  ≤  64*2^k*(m+d+2)^2 := by gcongr
  exact (shortVisitedBasicIn rb law D large ad H hit l.work child (by short_layout l) w fit
    (by omega) (short_final_required D large ad child high)).2

/-- Projection, the final basic query and the mapped finish in the assigned window,
starting from the exact returned history of the slide call. -/
theorem shortSuffixIn {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    InstallWindow.Safety w (basicSuffix Mapped.basicCode) (WithHistory l (live l low D r) r.calls) :=
  suffixInOfBasic (basic_of_endpoint rb) D large ad child high w ((shortBudget₂_covers child D).fits fit)
    (shortFinalBasicIn rb law D large ad child high w fit)

private theorem textRoom {m d} (D : Mat m d) (child : ℕ) (w : Window)
    (fit : (shortBudget₂ child D).fits w) : 2^48  ≤  w.hi := by
  have pow : 2^48  ≤  (m+d+2)^96 :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 48 ≤ 96)).trans (Nat.pow_le_pow_left (by omega) 96)
  have area : (m+d+2)^96*(width D+2)  ≤  (shortBudget₂ child D).top :=
    (le_max_right ..).trans (Nat.le_add_left ..)
  exact (pow.trans (Nat.le_mul_of_pos_right _ (by omega))).trans (area.trans fit.1)

theorem shortFuelTextRoom (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d)
    (child : ℕ) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    256<w.hi ∧ (lowered (SlideSelectedV2.called (SlideOracleV2.basicProvider basic))).size ≤ w.hi ∧
      (lowered (basicSuffix Mapped.basicCode)).size ≤ w.hi := by
  have cap := textRoom D child w fit
  have called : (lowered (SlideSelectedV2.called (SlideOracleV2.basicProvider basic))).size ≤ 2^48 := by
    change (lowered (SlideCalls.invoke (SlideSelectedV2.slideText Mapped.basicCode) [(0,0),(1,1),(2,2),(5,5),(10,18)])).size ≤ 2^48
    decide +kernel
  have suffix : (lowered (basicSuffix Mapped.basicCode)).size ≤ 2^48 := by decide +kernel
  exact ⟨(by decide : 256<2^48).trans_le cap,called.trans cap,suffix.trans cap⟩

theorem shortSuffixPhase_of_accesses {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    let t := basicSuffix Mapped.basicCode
    let P := WithHistory l (live l low D r) r.calls
    let E := Face.bankArea ∪ Finset.Ico child (shortBudget child D).top
    ShortBank.Accesses w E t P → ShortBank.Phase w E t P := by
  intro l r t P E
  obtain ⟨hi,_,size⟩ := shortFuelTextRoom (basic_of_endpoint rb) D child w fit
  exact ShortBank.phase_of_accesses hi size (shortSuffixIn rb law D large ad child high w fit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
