import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepVisitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideSweep (remaining cursor base)
open private observe from LinftySVP.Layered.Impl.ReduceBasis.SlideFullSweep

/-- Uniform price of the actual selected move, without a provider or an arena
ceiling in the price. The false prefix case is outside this physical run. -/
noncomputable def itemStepsV2 {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (U : Change d) (s : Ledger) (i n : ℕ) : ℕ := by
  classical
  exact if v : SlideArena.Prefix (s.calls++(C5.moveAt o B U i n false).calls) h then moveFeeV2 o B U l s i n v else 0

noncomputable def tailStepsV2 {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) : ℕ → ℕ → Change d → Ledger → ℕ
  | 0,_,_,_ => 3
  | n+1,i,U,s => let r := C5.moveAt o B U i (d-i) false
    12+itemStepsV2 o B l U s i (d-i)+tailStepsV2 o B l n (i+1) r.out (s.afterRun r)

private theorem itemCountV2 {m d k h} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (visits : ∀ q∈h, SlideVisitV2.Visit s hi q.basis) (B : Mat m d) (l : Layout m d k h)
    (top : ℕ) (cap : SlideVisitV2.Bound l hi top) (U : Change d) (z : Ledger) (i n : ℕ) (hn : n≤d)
    (hit : SlideArena.Prefix (z.calls++(C5.moveAt o B U i n false).calls) h) :
    let v := view l B top
    let r := C5.moveAt o B U i n false
    Paid (SlideVisitV2.sweepMoveText s.code) v.area (SlideSweep.args v k U z i n) (SlideSweep.returned v k r.out (z.afterRun r) i n)
      (itemStepsV2 o B l U z i n) := by
  rw [itemStepsV2,dif_pos hit]
  exact moveV2 o s visits l B U z top i n cap hn hit

private theorem countTailV2 {m d k h} (o : Oracle) (provider : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (visits : ∀ q∈h, SlideVisitV2.Visit provider hi q.basis) (B : Mat m d) (l : Layout m d k h)
    (top : ℕ) (cap : SlideVisitV2.Bound l hi top) (n i : ℕ) (test : ℤ) (U : Change d) (s : Ledger)
    (hit : SlideArena.Prefix (s.calls++(remaining o B i n U).calls) h)
    (past : d-k ≤ i) (cnt : i+n=max (d-k+1) k) (on : 0<test ↔ 0<n) :
    let v := view l B top
    let r := remaining o B i n U
    Paid (SlideSweep.loop (SlideVisitV2.sweepMoveText provider.code)) v.area (cursor v k U s i test) (base v k r.out (s.afterRun r)) (tailStepsV2 o B l n i U s) := by
  intro v r
  let t := SlideVisitV2.sweepMoveText provider.code
  have hc : ctl∈v.area := v.within (by simp [SlideSweep.controls])
  induction n generalizing i test U s with
  | zero =>
    change Paid (SlideSweep.loop t) _ _ (base v k U (s.afterRun (pure U))) 3
    rw [Ledger.pure_eq]
    exact Paid.done (x := test) (by omega) (fun _ h => h.2) hc
      (fun u hu => SlideSweep.baseKeep v ((SameOutside.refl SlideSweep.controls u).update (by simp [SlideSweep.controls]) 1) hu.1.1)
  | succ n ih =>
    let a := C5.moveAt o B U i (d-i) false
    let A := s.afterRun a
    let next := remaining o B (i+1) n a.out
    let z : ℤ := (k : ℤ)-(i+1)
    have pos : SlideArena.Prefix ((s.calls++a.calls)++next.calls) h := by
      simpa only [SlideSweep.remaining_succ,SlideHistory.bind_calls,List.append_assoc,a,next] using hit
    have child := itemCountV2 o provider visits B l top cap U s i (d-i) (Nat.sub_le ..) pos.left
    have p := (SlideSweep.preparePath (i := i) v 6 i (fun _ h => h.2)).weaken
      (P' := cursor v k U s i test) (fun _ h => h.1) (fun _ x => x)
    have pre := SlideStraightCost.paid p (show SlideStraightCost.price (SlideSweep.prepare 6)=some 6 from rfl)
    have tick := SlideStraightCost.paid (SlideSweep.tickPath (U := a.out) (s := A) (i := i) (l := d-i) (k := k) v)
      (show SlideStraightCost.price (Layered.block SlideSweep.tickOps)=some 3 from rfl)
    have rest := ih (i+1) z a.out A pos (by omega) (by omega) (by dsimp [z]; omega)
    have done := Paid.more (t := SlideSweep.body t) (on.mpr (by omega)) (fun _ h => h.2) hc
      (fun _ h => SlideSweep.guardReset v h) (pre.seq (child.seq tick)) rest
    dsimp only [r]; rw [SlideSweep.remaining_succ,Ledger.bind_eq]
    apply done.widen (fun _ => id) (fun _ => id)
    change 3+(6+(itemStepsV2 o B l U s i (d-i)+3))+tailStepsV2 o B l n (i+1) a.out A ≤
      12+itemStepsV2 o B l U s i (d-i)+tailStepsV2 o B l n (i+1) a.out A
    omega

noncomputable def sweepStepsV2 {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (U : Change d) (past : List Query) :=
  let q := d-k
  let s := initialLedger past
  let a := C5.moveAt o B U 0 q false
  SlideSweep.frameReserve d+10+itemStepsV2 o B l U s 0 q+tailStepsV2 o B l (max (k-1) q-q+1) q a.out (s.afterRun a)

attribute [local irreducible] C5.moveAt C5.primalSweep SlideSweep.remaining

/-- All physical moves are priced separately at their selected history and
basis. The only initial charge is the same frame opening and ten instructions. -/
theorem runCountedV2 {m d k total} (o : Oracle) (provider : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (visits : ∀ q∈total, SlideVisitV2.Visit provider hi q.basis) (l : Layout m d k total) (B : Mat m d)
    (U : Change d) (past : List Query) (top : ℕ) (cap : SlideVisitV2.Bound l hi top)
    (hit : SlideArena.Prefix (past++(C5.primalSweep o B k U).calls) total) :
    let r := C5.primalSweep o B k U
    Paid (SlideVisitV2.primalSweepText provider.code) (area l top) (SlideShort.WithHistory l (inputs l B U past) past)
      (SlideShort.WithHistory l (exitWords l past r) (past++r.calls)) (sweepStepsV2 o B l U past) := by
  intro r
  let v := view l B top
  let s := initialLedger past
  let q := d-k
  let n := max (k-1) q-q+1
  let a := C5.moveAt o B U 0 q false
  let b := remaining o B q n a.out
  have pos : SlideArena.Prefix ((s.calls++a.calls)++b.calls) total := by
    simpa only [SlideSweep.model,SlideHistory.bind_calls,List.append_assoc,s,initialLedger,q,n,a,b] using hit
  have child := itemCountV2 o provider visits B l top cap U s 0 q (Nat.sub_le ..) pos.left
  have first := SlideStraightCost.paid (SlideSweep.resetPath (k := k) (U := U) (s := s) v) (show SlideStraightCost.price SlideSweep.reset=some 1 from rfl)
  have prep := SlideStraightCost.paid (SlideSweep.preparePath (k := k) (U := U) (s := s) (i := 0) v 5 k (fun _ h => h.1.2.2))
    (show SlideStraightCost.price (SlideSweep.prepare 5)=some 6 from rfl)
  have begin := SlideStraightCost.paid (SlideSweep.beginPath (i := 0) (l := q) (k := k) (U := a.out) (s := s.afterRun a) v) (show SlideStraightCost.price (Layered.block SlideSweep.beginOps)=some 3 from rfl)
  have rest := countTailV2 o provider visits B l top cap n q 1 a.out (s.afterRun a) pos le_rfl (by dsimp [q,n]; omega) (by dsimp [n]; omega)
  have path := first.seq (prep.seq (child.seq (begin.seq rest)))
  have eq : r=a >>= fun V => remaining o B q n V := SlideSweep.model ..
  have value : r.out=b.out := (congrArg Run.out eq).trans rfl
  have lgr := (congrArg (fun x => s.afterRun x) eq).trans (Ledger.bind_eq ..)
  have ctrl := path.widen (fun _ h => h) (fun _ h => observe l B past r (by change base v k r.out (s.afterRun r) _; rw [value,lgr]; exact h)) le_rfl
  have full := SlideLink.paid openTexts _ (opening l B U past hit.left top) (ctrl.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))
  apply full.widen (fun _ => id) (fun _ => id)
  change SlideSweep.frameReserve d+(1+(6+(itemStepsV2 o B l U s 0 q+(3+tailStepsV2 o B l n q a.out (s.afterRun a))))+0) ≤
    SlideSweep.frameReserve d+10+itemStepsV2 o B l U s 0 q+tailStepsV2 o B l n q a.out (s.afterRun a)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
