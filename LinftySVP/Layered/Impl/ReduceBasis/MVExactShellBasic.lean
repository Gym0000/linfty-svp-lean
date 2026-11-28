import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitBasicFuelV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelShell
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Window

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps FasterSVP.GDD26

/-- The copied plane and the whole dense prepared arena fit at the caller's actual work cursor. -/
theorem shell_basic_space {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    let r := d-j
    let cur := visitWork p B j
    askWork cur m r + 64*2^r*(m+r+2)^2 ≤ reserveTop p B := by
  intro r cur
  let s := reserveSlice m d (width B)
  have rd : r≤d := Nat.sub_le ..
  have totals : cur+9*s ≤ reserveTop p B := reserve_visit_work_room p B ad hp hj
  have packet : askWork cur m r ≤ cur+s := reserve_ask _ m d r _ rd
  have dense : 64*2^r*(m+r+2)^2 ≤ s := reserve_basic_cells m _ rd
  omega

private theorem smallLLL {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let r := d-j
    let D := visitDual B j
    let q := askWork (visitWork p B j) m r
    ShortLLLIn w (BasicPreparation.scratch q m r) D := by
  intro r D q
  let t := BasicPreparation.scratch q m r
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have cons : 8388608≤x^23 := Nat.pow_le_pow_left hx 23
  have words : Kern4.kernelWords m r (width D) ≤ reserveWords m d (width B) := calc
    _ ≤ x^23*x^8*(x^16*(width B+2)) := Nat.mul_le_mul
      (Nat.mul_le_mul cons (Nat.pow_le_pow_left (by (dsimp [r,x]; omega)) 8)) (reserve_dual_width B ad j)
    _ = x^47*(width B+2) := by rw [←Nat.mul_assoc,←pow_add,←pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<x) (by decide : 47≤304))
  have top : Kern3.requiredTop t D ≤ w.hi := (small_basic_required p B hp ad hj).trans fit.1
  have high : 257<t := by
    have h := visit_work_high p B hp hj.le
    dsimp [t,BasicPreparation.scratch,q,askWork]; omega
  have rank := (visit_admissible B ad hj).independent
  have wide : Kern4.kernelWords m r (width D) ≤ (w.env 0).width := by
    have f : reserveWords m d (width B)+_+2 ≤ _ := fit.2
    omega
  have startup : 2565*(m+r+2)^2*(width D+2) ≤ (w.env 0).width := by
    apply le_trans _ wide
    unfold Kern4.kernelWords
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
  exact shortLLLIn_of_widths₂ w D t high rank
    (Kern4.startWidths₂_linear D rank ((le_max_left ..).trans top) (Kern.window_bits w)
      ((le_max_right ..).trans top) startup) (Kern4.visitBounds₂_linear D rank wide)

/-- Both adjacent pieces of the selected basic call execute in the caller's reserved window. -/
theorem shell_basic_at_visit {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (small : d-j<4) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    BasicShell w (askWork (visitWork p B j) m (d-j)) (visitDual B j) := by
  let r := d-j
  let D := visitDual B j
  let q := askWork (visitWork p B j) m r
  let fp := Mapped.frame q m r
  let up := LLL.uBase (BasicPreparation.scratch q m r) m r
  let C := applyChange D (lll D).out
  let lim := preparedPointerLimit fp C
  have hq : 257<q := by
    have h := visit_work_high p B hp hj.le
    dsimp only [q,askWork]; omega
  have room := Mapped.basicRoom q m r hq
  have space : q+64*2^r*(m+r+2)^2 ≤ w.hi := (shell_basic_space p B hp ad hj).trans fit.1
  obtain ⟨packet,winner,dims⟩ := shortBasicVisitRoom D q
  have packet : Mapped.preparedBase fp r+2*(m*r)<w.hi := packet.trans_le space
  have fitW : reserveWords m d (width B)+_+2 ≤ _ := fit.2
  have operands : Mapped.widthArg D (lll D).out+r+2 ≤ (w.env 0).width :=
    (shell_basic_words B ad hj).trans (by omega)
  have paid := shell_visit_work B hj
  have child : childRun D=query (@basicMV) D := ite_eq_left small
  change _ + _ + (childRun D).work ≤ _ at paid
  rw [child] at paid
  have cost : (query (@basicMV) D).work ≤ (exactMV B).work := by omega
  have raw := cost
  rw [(SlideOracle.query_fields (@basicMV) D).2.2.1] at cost
  rw [Mapped.pooled (@basicMV) D (lll D) rfl] at raw
  have count (n : ℕ) (hn : n ≤ (basicMV D).work) : n.size ≤ (w.env 0).width :=
    (reserve_work_bits B ad (hn.trans (by omega))).trans (by omega)
  have lw : (lll D).work.size ≤ (w.env 0).width := (reserve_work_bits B ad (by omega)).trans (by omega)
  have rank := visit_admissible B ad hj
  have nz := (prepared_shortest C (fullColRank_mul_intMatrix D rank.independent _ (lll_unit D)) rank.positive).2.1
  have bd : GlueTailBounds w D (lll D) fp up lim := ⟨room.uHigh,room.changeEnd,
    lt_of_le_of_lt (Nat.le_add_right ..) packet,(winner.trans space),by omega,?_,operands,count,Top.FillPeak.basicGood D⟩
  case refine_1 =>
    intro zero
    apply nz
    change position C (svpPrepared C).out=0
    change (svpPrepared C).out=0 at zero
    rw [zero]
    exact Matrix.mulVec_zero C
  constructor
  · intro u h
    change width D+width C+width (intMatrixRat (lll D).out)+zwidth (svpPrepared C).out+r+2 ≤ _ at operands
    obtain ⟨v,k,st,_⟩ := shortBasicFront D q hq w packet (dims.trans_le space) (by omega) (by change width C ≤ _; omega) lw
      (smallLLL p B hp ad hj w fit) u h
    exact ⟨v,k,st⟩
  · exact InstallWindow.Runs.safety (glueTailIn w D (lll D) fp up 0 0 lim bd)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
