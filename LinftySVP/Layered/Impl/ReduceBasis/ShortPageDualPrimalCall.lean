import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSingleInvoke

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideDualMove SlideVisitV2
open SlidePrimal (Layout)

theorem dualPrimalCallP {m d hist} (win : Window) (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (B : Mat m d) (l : Layout m d hist) (room : work l+96<win.hi) (mw : m<win.hi) (dw : d<win.hi)
    (bill : (C5.dualMove o B).localOps.size ≤ (win.env 0).width)
    (peak : (C5.dualMove o B).peak.size ≤ (win.env 0).width)
    (inside : Top.PFrag win (SlidePrimalV2.text s.code) (SlideSingle.region (child l) (primalTop hi (child l)))
      (SlidePrimal.entry (child l) (reverseDual B)) (SlideSingle.returned (child l) (C5.primal o (reverseDual B)))
      (SlidePrimal.fee o (reverseDual B) (child l)+SlideOracleV2.extra (reverseDual B))) :
    let D := reverseDual B
    let q := C5.primal o D
    Top.PFrag win ((SlideCalls.invoke (SlidePrimalV2.text s.code) (SlideSingle.bindings 0 1 18 19))) (dualCallArea hi l) (fun u => SlideMemory.Known (before l B) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun v => SlideMemory.Known (after o B l) v ∧ SlideDurable.Packed v (hist++q.calls) l.desc l.data)
      (73+(SlidePrimal.fee o D (child l)+SlideOracleV2.extra D)+63) := by
  intro D q
  let c := SlideDualMove.child l
  have size : SlidePort.wordsUsed q.calls=d+2*(m*d) := by simp [q,SlideHistory.primal_calls,SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc]
  rw [SlideDualMove.model] at bill peak
  have bw : (arithmeticFee (firstWidth B)+q.localOps).size ≤ (win.env 0).width :=
    (Nat.size_le_size ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))).trans bill
  have pw : (max (firstWidth B) q.peak).size ≤ (win.env 0).width :=
    (Nat.size_le_size ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans peak
  have go := singleCallP win c D q (SlidePrimalV2.text s.code) l.fp 0 1 18 19 (arithmeticFee (firstWidth B)) (firstWidth B)
    (primalTop hi c) (SlidePrimal.fee o D c + SlideOracleV2.extra D) SlideShort.low (by dual_layout l)
    (by change l.fp+96 ≤ work l; dual_layout l) (by change l.zp+d+2*(m*d) ≤ l.fp; dual_layout l)
    ⟨by change 257<Upos l; dual_layout l,Or.inr (by change l.fp+96 ≤ Upos l; dual_layout l)⟩
    (by decide) (by decide) (by decide) (by decide) (by simp [q,SlideHistory.primal_calls]) size room mw dw
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ bw pw inside
  apply keepWindow go (fun _ h => h)
  · intro u h
    refine ⟨Journal.read (j := Journal.entry (before l B)) (fun _ hit => known_of_mem h.1 hit) ?_,h.2⟩
    slide_read_sources
  · intro u v h fr out
    refine ⟨Journal.read (Journal.record (j := Journal.entry (before l B)) (fun _ hit => known_of_mem h.1 hit) fr out.1) ?_,out.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals change SameOutside (dualCallArea hi l) u v at fr
    all_goals dsimp only [c,SlideDualMove.child] at *; simp only [dualCallArea] at *; dual_call_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
