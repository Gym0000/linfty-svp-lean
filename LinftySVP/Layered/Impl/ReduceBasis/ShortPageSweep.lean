import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOneTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideSweep (View base startAt args cursor remaining)
attribute [local irreducible] C5.primalSweep C5.moveAt

abbrev SweepMoveRun {m d} (w : Window) (o : Oracle) (t : Text) (B : Mat m d) (k : ℕ)
    (v : SlideSweep.View d) (U : Change d) (s : Ledger) (i len : ℕ) :=
  let r := moveAt o B U i len false
  InstallWindow.Runs w t (args v k U s i len) (SlideSweep.returned v k r.out (s.afterRun r) i len)

def SweepTailWindows {m d} (w : Window) (o : Oracle) (t : Text) (B : Mat m d) (k : ℕ) (v : SlideSweep.View d) :
    ℕ → ℕ → Change d → Ledger → Prop
  | 0,_,_,_ => True
  | n+1,i,U,s =>
    let r := moveAt o B U i (d-i) false
    SweepMoveRun w o t B k v U s i (d-i) ∧ SweepTailWindows w o t B k v n (i+1) r.out (s.afterRun r)

private theorem sweepPrepare {d k U s i} (w : Window) (v : SlideSweep.View d) (r : R) (j : ℕ)
    (read : ∀ u, startAt v k U s i u → u r.val=(j : ℤ))
    (hi : 256<w.hi) (dw : d<w.hi) (jw : j<w.hi) :
    InstallWindow.Runs w (SlideSweep.prepare r) (startAt v k U s i) (args v k U s i (d-j)) := by
  apply InstallWindow.recover (SlideSweep.preparePath v r j read)
  intro u hu
  have a := hu.1.2.1
  have b := read u hu
  let out := evalBlock (SlideSweep.lengthOps r) u
  have pre : Steps w (Layered.block (SlideSweep.lengthOps r)) u out 2 := by
    apply Steps.block
    simp [SlideSweep.lengthOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,a,b]
    window_close
  have z : out 7=(d : ℤ)-j := by simp [out,SlideSweep.lengthOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,a,b]
  have wide : bits (out 7) ≤ (w.env 0).width := by
    rw [z]; exact Top.fillNatDiffBits (Top.abBelow dw) (Top.abBelow jw)
  by_cases on : 0<out 7
  · exact ⟨out,2+(1+0),pre.seq (Steps.ifTrue on hi wide (Steps.skip w out))⟩
  · have stop : safeBlock w [.const 7 0] out := by
      simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]; window_close
    exact ⟨_,2+(1+1+2),pre.seq (Steps.ifFalse on hi wide (Steps.block _ stop))⟩

private theorem sweepTick {d k U s i len} (w : Window) (v : SlideSweep.View d) (hi : 256<w.hi)
    (kw : k<w.hi) (iw : i+1<w.hi) :
    InstallWindow.Runs w (Layered.block SlideSweep.tickOps) (SlideSweep.returned v k U s i len)
      (cursor v k U s (i+1) ((k : ℤ)-(i+1))) := by
  apply InstallWindow.recover (SlideSweep.tickPath v)
  intro u h
  refine ⟨_,_,Steps.block _ ?_⟩
  simp [SlideSweep.tickOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
    operands,Op.eval,Finsupp.update_apply,h.1.2,h.1.1.2.2]
  (repeat' apply And.intro) <;> first
    | exact_mod_cast Top.bitsBelow iw
    | (rw [←Nat.cast_one,←Nat.cast_add]; exact Top.bitsBelow iw)
    | window_close

private theorem sweepTail {m d} (w : Window) (o : Oracle) (t : Text) (B : Mat m d) (k : ℕ)
    (v : SlideSweep.View d) (n i : ℕ) (test : ℤ) (U : Change d) (s : Ledger)
    (hi : 256<w.hi) (dw : d+1<w.hi) (kd : k≤d)
    (past : d-k ≤ i) (cnt : i+n=max (d-k+1) k) (on : 0<test ↔ 0<n) (wt : bits test ≤ (w.env 0).width)
    (visits : SweepTailWindows w o t B k v n i U s) :
    let r := remaining o B i n U
    InstallWindow.Runs w (SlideSweep.loop t) (cursor v k U s i test) (base v k r.out (s.afterRun r)) := by
  induction n generalizing i test U s with
  | zero =>
    intro r u h
    have endAt : ¬0<u 140 := by rw [h.2]; omega
    refine ⟨_,3,Steps.whileDone (body := SlideSweep.body t) (r := (140:R)) endAt hi
      (by change bits (u 140) ≤ _; rw [h.2]; exact wt),?_⟩
    change base v k U (s.afterRun (pure U)) _
    rw [Ledger.pure_eq]
    exact SlideSweep.baseKeep v ((SameOutside.refl SlideSweep.controls u).update (by simp [SlideSweep.controls]) 1) h.1.1
  | succ n ih =>
    let r := moveAt o B U i (d-i) false
    let z : ℤ := (k : ℤ)-(i+1)
    have fresh : bits z ≤ (w.env 0).width := by
      change bits ((k : ℤ)-((i : ℤ)+1)) ≤ _
      rw [←Nat.cast_one,←Nat.cast_add]
      exact Top.fillNatDiffBits (Top.abBelow (by omega)) (Top.abBelow (by omega))
    intro tail u h
    obtain ⟨v₁,a,prep,ready⟩ := sweepPrepare (i := i) w v 6 i (fun _ a => a.2) hi (by omega) (by omega) u h.1
    obtain ⟨v₂,b,move,res⟩ := visits.1 _ ready
    obtain ⟨v₃,c,tick,ctrl⟩ := sweepTick w v hi (by omega) (by omega) _ res
    obtain ⟨last,j,rest,hout⟩ := ih (i+1) z r.out (s.afterRun r) (by omega) (by omega)
      (by dsimp [z]; omega) fresh visits.2 _ (SlideSweep.guardReset v ctrl)
    refine ⟨last,_,Steps.whileMore (r := (140:R)) (by change 0<u 140; rw [h.2]; exact on.mpr (by omega)) hi
      (by change bits (u 140) ≤ _; rw [h.2]; exact wt) (prep.seq (move.seq tick)) rest,?_⟩
    change base v k (remaining o B i (n+1) U).out (s.afterRun (remaining o B i (n+1) U)) last
    rw [SlideSweep.remaining_succ,Ledger.bind_eq]
    exact hout

theorem sweepControllerP {m d} (w : Window) (o : Oracle) (t : Text) (B : Mat m d) (k : ℕ)
    (v : SlideSweep.View d) (U : Change d) (s : Ledger) (hi : 256<w.hi) (dw : d+1<w.hi) (kd : k≤d) :
    let q := d-k
    let n := max (k-1) q-q+1
    let a := moveAt o B U 0 q false
    SweepMoveRun w o t B k v U s 0 q → SweepTailWindows w o t B k v n q a.out (s.afterRun a) →
    let p := primalSweep o B k U
    InstallWindow.Runs w (SlideSweep.code t) (base v k U s) (base v k p.out (s.afterRun p)) := by
  intro q n a first rest p
  have reset : InstallWindow.Runs w SlideSweep.reset (base v k U s) (startAt v k U s 0) := by
    apply InstallWindow.recover (SlideSweep.resetPath v)
    intro u _; refine ⟨_,_,Steps.block [.const 6 0] ?_⟩
    simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]; window_close
  have start : InstallWindow.Runs w (Layered.block SlideSweep.beginOps)
      (SlideSweep.returned v k a.out (s.afterRun a) 0 q) (cursor v k a.out (s.afterRun a) q 1) := by
    apply InstallWindow.recover (SlideSweep.beginPath v)
    intro u h; refine ⟨_,_,Steps.block _ ?_⟩
    simp [SlideSweep.beginOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
      operands,Op.eval,Finsupp.update_apply,h.2]
    window_close
  have eq : p=a >>= fun V => remaining o B q n V := SlideSweep.model ..
  rw [((congrArg Run.out eq).trans rfl),(congrArg (fun x => s.afterRun x) eq).trans (Ledger.bind_eq ..)]
  apply reset.seq
  apply (sweepPrepare w v 5 k (fun _ h => h.1.2.2) hi (by omega) (by omega)).seq
  apply first.seq
  apply start.seq
  exact sweepTail w o t B k v n q 1 a.out (s.afterRun a) hi dw kd le_rfl (by dsimp [q,n]; omega)
    (by dsimp [n]; omega) (Top.bitsBelow (by omega : 1<w.hi)) rest

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
