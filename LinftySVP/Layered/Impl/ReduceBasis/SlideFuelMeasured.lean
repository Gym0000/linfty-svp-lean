import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepReserve

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private markedAction markedReset from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelReachable
open private actionPaid from LinftySVP.Layered.Impl.ReduceBasis.SlideFuelPaid

def total {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (cost : ℕ → Change d → Ledger → ℕ) : ℕ → Change d → Ledger → ℕ
  | 0,_,_ => 0
  | n+1,U,s => let q := C5.tour o B k U
    cost (n+1) U s+(if q.out.1 then total o B k cost n q.out.2 (s.afterRun q) else 0)

def Measured {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (v : View d) (t : Text) (cost : ℕ → Change d → Ledger → ℕ) :
    ℕ → Change d → Ledger → Prop
  | 0,_,_ => True
  | n+1,U,s => let q := C5.tour o B k U
    Paid t v.area (marked v U (withCredit s) (n+1)) (tagged v q.out ((withCredit s).afterRun q) (n+1)) (cost (n+1) U s) ∧
      (q.out.1=true → Measured o B k v t cost n q.out.2 (s.afterRun q))

private theorem measuredLoop {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (v : View d) (t : Text)
    (cost : ℕ → Change d → Ledger → ℕ) (n : ℕ) (U : Change d) (s : Ledger) (child : Measured o B k v t cost n U s) :
    let r := slideLoop o B k n U
    Paid (loop t) v.area (marked v U (withCredit s) n) (state v r.out (s.afterRun r) 0) (total o B k cost n U s+3+9*n) := by
  intro r
  have hc : ctl∈v.area := v.within (by simp [controls])
  induction n generalizing U s with
  | zero =>
    have eq : s.afterRun (slideLoop o B k 0 U)=withCredit s := by simp [slideLoop,Ledger.afterRun,paid,withCredit]
    change Paid (loop t) _ _ (state v U (s.afterRun (slideLoop o B k 0 U)) 0) _
    rw [eq]
    have exit : Paid (loop t) v.area (state v U (withCredit s) 0) (state v U (withCredit s) 0) 3 :=
      Paid.done (x := 0) (by decide) (fun _ h => h.2.2) hc (stateReset v U (withCredit s) 0)
    exact exit.widen (fun _ h => h.1) (fun _ => id) (by omega)
  | succ n ih =>
    let q := tour o B k U
    let a := s.afterRun q
    let V := q.out.2
    let tail := fun p : Bool × Change d => if p.1 then slideLoop o B k n p.2 else pure p.2
    have re : r=q >>= tail := rfl
    have ledger : s.afterRun r=a.afterRun (tail q.out) := (congrArg (fun z => s.afterRun z) re).trans (Ledger.bind_eq ..)
    have value : r.out=(tail q.out).out := rfl
    rw [ledger,value]
    have sub := child.1
    change Paid t _ _ (tagged v q.out ((withCredit s).afterRun q) (n+1)) (cost (n+1) U s) at sub
    rw [after_credit] at sub
    have guard : ∀ u, marked v U (withCredit s) (n+1) u → u 8=((n+1 : ℕ) : ℤ) := fun _ h => h.1.2.2
    cases tag : q.out.1 with
    | true =>
      have term : tail q.out=slideLoop o B k n V := by simp [tail,tag,V]
      rw [term]
      have step : Paid branch v.area (tagged v q.out (withCredit a) (n+1)) (marked v V (withCredit a) n) 3 := by
        apply Paid.yes (c := 2) (x := 1) (by decide) (fun _ h => by simpa [tag] using h.2)
        apply (markedAction v .next V (withCredit a) (n+1)).widen
          (fun _ h => ⟨h.1,Or.inr (by simpa [tag] using h.2)⟩) _ le_rfl
        simp [marked,state,Action.amount,Action.fuel]
      have go := Paid.more (t := body t) (by positivity) guard hc (fun _ h => markedReset v V (withCredit a) n h)
        (sub.seq step) (ih V a (child.2 tag))
      exact go.widen (fun _ => id) (fun _ => id) (by
        simp only [total,show (C5.tour o B k U).out.1=q.out.1 from rfl,tag,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false]
        try dsimp only [a,V,q]
        omega)
    | false =>
      have term : tail q.out=pure V := by simp [tail,tag,V]
      rw [term,Ledger.pure_eq]
      have step : Paid branch v.area (tagged v q.out (withCredit a) (n+1)) (state v V a 0) 6 := by
        apply Paid.no (c := 3) (x := 0) (by decide) (fun _ h => by simpa [tag] using h.2) hc (stateReset v V a 0)
        apply (actionPaid v .stop V (withCredit a) (n+1)).widen (fun _ h => h.1) _ le_rfl
        simp [state,Action.amount,Action.fuel,withCredit]
      have exit : Paid (loop t) v.area (state v V a 0) (state v V a 0) 3 :=
        Paid.done (x := 0) (by decide) (fun _ h => h.2.2) hc (stateReset v V a 0)
      have go := Paid.more (t := body t) (by positivity) guard hc (stateReset v V a 0) (sub.seq step) exit
      exact go.widen (fun _ => id) (fun _ => id) (by
        simp only [total,show (C5.tour o B k U).out.1=q.out.1 from rfl,tag,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false]
        try dsimp only [a,V,q]
        omega)

/-- Count the actual selected tour charges, stopping at the first false improvement flag. -/
theorem sumPaid {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (v : View d) (t : Text)
    (cost : ℕ → Change d → Ledger → ℕ) (n : ℕ) (U : Change d) (s : Ledger) (child : Measured o B k v t cost n U s) :
    let r := slideLoop o B k n U
    Paid (code t) v.area (marked v U s n) (state v r.out (s.afterRun r) 0) (total o B k cost n U s+reserve n) := by
  have init : Paid (Layered.block Action.credit.ops) v.area (marked v U s n) (marked v U (withCredit s) n) 2 := by
    change Paid _ _ _ (fun u => raw v U s.calls s.peak ((s.ops+1 : ℕ) : ℤ) n u ∧ Bit u) 2
    simpa [Action.amount,Action.fuel,Action.ops] using markedAction v .credit U s n
  exact (init.seq (measuredLoop o B k v t cost n U s child)).widen (fun _ => id) (fun _ => id) (by unfold reserve; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
