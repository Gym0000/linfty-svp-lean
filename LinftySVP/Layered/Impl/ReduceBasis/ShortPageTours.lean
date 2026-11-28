import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame
import LinftySVP.Layered.Impl.ReduceBasis.SlideFuelMeasured

/-! Window-local execution of the real tour controller. Only visits taken
by this run request a tour, and both the successful and the stopped branch
account for the temporary extra ledger unit. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideFuel
open private SlideFuel.markedAction SlideFuel.markedReset from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelReachable

def TourWindows {m d} (w : Window) (o : Oracle) (B : Mat m d) (k : ℕ) (v : SlideFuel.View d) (t : Text) :
    ℕ → Change d → Ledger → Prop
  | 0,_,_ => True
  | n+1,U,s =>
    let r := tour o B k U
    InstallWindow.Safety w t (marked v U (withCredit s) (n+1)) ∧
      (r.out.1=true → TourWindows w o B k v t n r.out.2 (s.afterRun r))

private theorem fuelActionP {d} (w : Window) (v : SlideFuel.View d) (act : SlideFuel.Action) (U : Change d)
    (s : Ledger) (n : ℕ) (hi : 256<w.hi) (ws : s.ops.size ≤ (w.env 0).width) (wn : n.size ≤ (w.env 0).width) :
    Top.PFrag w (Layered.block act.ops) v.area (marked v U s n)
      (fun u => SlideFuel.raw v U s.calls s.peak (act.amount s.ops) (act.fuel n) u ∧ Bit u) act.ops.length := by
  apply recoverPaid (SlideFuel.markedAction v act U s n)
  intro u h
  refine ⟨_,_,Steps.block act.ops ?_⟩
  cases act <;> simp [Action.ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
    memoryAddresses,operands,Finsupp.update_apply,(h.1.2.1),(h.1.2.2)] <;>
    (repeat' apply And.intro) <;> first | exact ws | exact wn | window_close

private theorem tourLoopSafety {m d} (w : Window) (o : Oracle) (B : Mat m d) (k : ℕ) (v : SlideFuel.View d)
    (t : Text) (cost : ℕ → Change d → Ledger → ℕ) (n : ℕ) (U : Change d) (s : Ledger) (hi : 256<w.hi)
    (measured : Measured o B k v t cost n U s) (tours : TourWindows w o B k v t n U s)
    (wn : n.size ≤ (w.env 0).width) (bill : (s.ops+(slideLoop o B k n U).localOps+1).size ≤ (w.env 0).width) :
    InstallWindow.Safety w (loop t) (marked v U (withCredit s) n) := by
  induction n generalizing U s with
  | zero =>
    intro u hu
    have stop := hu.1.2.2
    exact ⟨_,3,Steps.whileDone (by change ¬0<u 8; omega) hi (by change bits (u 8) ≤ _; rw [stop]; exact Nat.zero_le _)⟩
  | succ n ih =>
    let q := tour o B k U
    let s' := s.afterRun q
    let tail (p : Bool × Change d) : Run (Change d) := if p.1 then slideLoop o B k n p.2 else pure p.2
    have e : (slideLoop o B k (n+1) U).localOps=q.localOps+(tail q.out).localOps := by rw [slideLoop]; rfl
    have cs : s'.ops=s.ops+q.localOps := rfl
    have acc : (withCredit s').ops.size ≤ (w.env 0).width :=
      (Nat.size_le_size (show s'.ops+1 ≤ s.ops+(slideLoop o B k (n+1) U).localOps+1 by omega)).trans bill
    intro u hu
    have pos := hu.1.2.2
    have flagWidth : bits (u (8:R).val) ≤ (w.env 0).width := by change bits (u 8) ≤ _; rw [pos]; exact wn
    obtain ⟨z,i,call,_,_,out⟩ := (recoverPaid measured.1 tours.1) u hu
    change tagged v q.out ((withCredit s).afterRun q) (n+1) z at out
    rw [after_credit] at out
    cases flag : q.out.1 with
    | true =>
      have one : z 9=1 := by simpa [flag] using out.2
      obtain ⟨a,j,next,_,_,raw,bit⟩ := (fuelActionP w v .next q.out.2 (withCredit s') (n+1) hi acc wn) z ⟨out.1,Or.inr one⟩
      have kept : marked v q.out.2 (withCredit s') n a := by
        refine ⟨?_,bit⟩
        simpa [state,Action.fuel,Action.amount] using raw
      have rcall : Steps w (body t) u a (i+(1+j)) := call.seq (Steps.ifTrue
        (by change 0<z 9; omega) hi (by change bits (z 9) ≤ _; rw [one]; exact Top.bitsBelow (by omega : 1<w.hi)) next)
      have eq : tail q.out=slideLoop o B k n q.out.2 := by simp [tail,flag]
      have newBill : (s'.ops+(slideLoop o B k n q.out.2).localOps+1).size ≤ (w.env 0).width := by
        rw [e,eq] at bill; simpa only [cs,Nat.add_assoc] using bill
      obtain ⟨last,h,rest⟩ := ih q.out.2 s' (measured.2 flag) (tours.2 flag)
        ((Nat.size_le_size (Nat.le_succ n)).trans wn) newBill _ (SlideFuel.markedReset v _ _ _ kept)
      exact ⟨last,_,Steps.whileMore (by change 0<u 8; omega) hi flagWidth rcall rest⟩
    | false =>
      have zero : z 9=0 := by simpa [flag] using out.2
      obtain ⟨a,j,stop,_,_,raw,_⟩ := fuelActionP w v .stop q.out.2 (withCredit s') (n+1) hi acc wn z
        ⟨out.1,Or.inl zero⟩
      have rcall := call.seq (Steps.ifFalse (a := Layered.block Action.next.ops) (r := (9:R))
        (by change ¬0<z 9; omega) hi (by change bits (z 9) ≤ _; rw [zero]; exact Nat.zero_le _) stop)
      have done : ((a.update ctl 1).update ctl 1) (8:R).val=0 := by
        simpa only [Finsupp.update_apply,show ctl=256 from rfl,show (8:R).val=8 by rfl,if_neg (by decide : (8:ℕ)≠256)]
          using (show a 8=0 from raw.2.2)
      have last := Steps.whileDone (body := body t) (r := (8:R)) (by rw [done]; decide) hi
        (by rw [done]; exact Nat.zero_le _)
      exact ⟨_,_,Steps.whileMore (by change 0<u 8; omega) hi flagWidth rcall last⟩

theorem toursP {m d} (w : Window) (o : Oracle) (B : Mat m d) (k : ℕ) (v : SlideFuel.View d) (t : Text)
    (cost : ℕ → Change d → Ledger → ℕ) (n : ℕ) (U : Change d) (s : Ledger) (hi : 256<w.hi)
    (measured : Measured o B k v t cost n U s) (tours : TourWindows w o B k v t n U s)
    (wn : n.size ≤ (w.env 0).width) (bill : (s.ops+(slideLoop o B k n U).localOps+1).size ≤ (w.env 0).width) :
    let r := slideLoop o B k n U
    Top.PFrag w (SlideFuel.code t) v.area (marked v U s n) (state v r.out (s.afterRun r) 0)
      (total o B k cost n U s+reserve n) := by
  apply recoverPaid (sumPaid o B k v t cost n U s measured)
  intro u hu
  have ws := (Nat.size_le_size (show s.ops ≤ s.ops+(slideLoop o B k n U).localOps+1 by omega)).trans bill
  obtain ⟨z,i,pay,_,_,credit,bit⟩ := fuelActionP w v .credit U s n hi ws wn u hu
  have ready : marked v U (withCredit s) n z := by
    refine ⟨?_,bit⟩
    simpa [state,withCredit,Action.amount,Action.fuel] using credit
  obtain ⟨last,j,path⟩ := tourLoopSafety w o B k v t cost n U s hi measured tours wn bill z ready
  exact ⟨_,i+j,pay.seq path⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
