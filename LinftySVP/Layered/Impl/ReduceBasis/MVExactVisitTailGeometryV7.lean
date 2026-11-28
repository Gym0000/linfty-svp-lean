import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitLedgerV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)
open ConditionBank (code)

structure TailPlaneOrder (a : IterationPlanes) (node m d r q : ℕ) : Prop where
  beginAt : a.basis=node+3
  source : a.basis+2*(m*d)=a.projected
  projectEnd : a.projected+2*(m*r)=a.dual
  dualEnd : a.dual+2*(m*r)=a.install
  installEnd : a.install+2*(r*r)=a.returned
  returnEnd : a.returned+2*(r*r)=a.lifted
  liftedEnd : a.lifted+2*(m*r)=a.reduced
  reduceEnd : a.reduced+2*(r*r)=a.combined
  combinedEnd : a.combined+2*(r*r)=a.embedded
  embeddedEnd : a.embedded+2*(d*d)=a.stop
  beforeChild : a.stop≤q

theorem visitTailPlaneOrder {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :
    TailPlaneOrder (visitPlanesAt p B j) (visitNode p B j) m d (d-j) (visitNode p B (j+1)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  let cur := visitWork p B j
  let D := visitDual B j
  change cur ≤ (if d-j<4 then askWork cur m (d-j) else SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia)
  split
  · dsimp [askWork]; omega
  · dsimp [SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.coeffBase,
      SlidePort.changeBase,SlidePort.basisBase]; omega

theorem visitSecondFeeIn {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let a := visitPlanesAt p B j
    let xs := secondMeters (visitLifted B j) (visitInstalled B j).out (visitReturned B j) a
    let old := visitInstallLedger B j
    let next := visitSecondLedger B j
    Top.PRule w (code secondFeeText) (parentFeeWrites fp)
      ([reg 14 fp,field fp 12 old.1,field fp 13 old.2]++xs.flatMap (parentTermArgs fp))
      [field fp 12 next.1,field fp 13 next.2] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro fp a xs old next
  let n := visitSecondWidth B j
  let r := d-j
  have sum : (xs.map Meter.amount).sum=n := by
    simp [xs,n,visitSecondWidth,secondMeters,secondWidth,Meter.amount,Mapped.change_width,Nat.add_assoc]
  obtain ⟨_,_,_,_,bill,peak⟩ := visitLedgerWords ad hj fit
  have wn : n≤(w.env 0).width := by
    have w := reserve_visit_operands B ad hj
    have hi := fit.2
    change reserveWords m d (width B)+_+2≤_ at hi
    have sm : n≤visitOperandBits B j := by
      dsimp only [n,visitSecondWidth,secondWidth,visitLifted,visitInstalled,visitReturned,visitOperandBits]; omega
    have inc := Nat.le_mul_of_pos_left (4*visitOperandBits B j+4) (by omega : 0 < m+d+2)
    omega
  have height := fit.1
  change reserveTop p B≤w.hi at height
  obtain ⟨base,_,high,dims⟩ := visit_frame_room p B hp ad hj
  change fp+96≤visitNode p B j at base
  change a.stop+3<reserveTop p B at high
  have md := Nat.le_mul_of_pos_right m ad.positive
  have ord := visitTailPlaneOrder p B j
  change TailPlaneOrder a (visitNode p B j) m d r _ at ord
  obtain ⟨f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,_⟩ := ord
  have ok (x : Meter) (hit : x∈xs) : visitMeterFits w x := by
    simp only [xs,secondMeters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact ⟨by decide,by decide,by decide,by omega,by omega,show a.lifted+2*(m*r)≤w.hi by omega,
        by omega,show r<w.hi by omega,C5.Widths.entry_of_width _ (le_trans (by dsimp only [n,visitSecondWidth,secondWidth]; omega) wn)⟩
    · refine ⟨by decide,by decide,by decide,by omega,by omega,show a.install+2*(r*r)≤w.hi by omega,
        show r<w.hi by omega,show r<w.hi by omega,C5.Widths.entry_of_width _ (le_trans ?_ wn)⟩
      rw [Mapped.change_width]; dsimp only [n,visitSecondWidth,secondWidth]; omega
    · refine ⟨by decide,by decide,by decide,by omega,by omega,show a.returned+2*(r*r)≤w.hi by omega,
        show r<w.hi by omega,show r<w.hi by omega,C5.Widths.entry_of_width _ (le_trans ?_ wn)⟩
      rw [Mapped.change_width]; dsimp only [n,visitSecondWidth,secondWidth]; omega
  have park : Safe (termWrites fp) (xs.flatMap (parentTermArgs fp)) := by
    simp only [xs,secondMeters,List.flatMap_cons,List.flatMap_nil,parentTermArgs,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first
      | (apply (park_scalar ..).mpr; simp [termWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega)
      | (apply park_plane; intro i lo hi; simp [termWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega)
  have run := visit_meters_in w xs fp old.1 old.2 (by omega) (by omega) ok park
  rw [sum] at run
  exact run ((Nat.size_le.mpr Nat.lt_two_pow_self).trans wn) bill peak

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
