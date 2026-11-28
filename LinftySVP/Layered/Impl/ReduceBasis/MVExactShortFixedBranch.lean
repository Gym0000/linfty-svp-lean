import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedWhile

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel SlideSteps ReturningHorizonBounds
open Constructors Resources ResourceRulesReturning
open private ShortBank.oneCheck ShortBank.appendChecks from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceSpan
open private ShortBank.backFixed from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedWhile

theorem FixedPaid.direct {t D P Q c} (spec : Paid t D P Q c)
    (ok : (fragment ctl (lowered t) 0).all directOp=true) : FixedPaid t D P Q c :=
  ⟨spec,fixedOfDirect ok _⟩

theorem FixedPaid.yes {r : R} {x : ℤ} {P Q : Memory → Prop} {a b D c}
    (pos : 0<x) (guard : ∀ m, P m → m r.val=x) (f : FixedPaid a D P Q c) :
    FixedPaid (.ifPos r a b) D P Q (1+c) := by
  refine ⟨Paid.yes pos guard f.spec,fun u hu => ?_⟩
  obtain ⟨z,_,physical,_,st,fixed⟩ := f.execution hu
  have on : 0<u r.val := (guard u hu) ▸ pos
  rw [Executed.yes on physical]
  let p := fragment ctl (lowered (.ifPos r a b)) 0
  let s : State := ⟨0,u,false,0,0⟩
  let v := testState r.val (s.pc+(lowered b).size+3) s
  have atP : At p s.pc (fragment ctl (lowered (.ifPos r a b)) s.pc) := At.self _
  obtain ⟨head,_,_,branch⟩ := Returning.if_parts atP
  have pc : v.pc=s.pc+(lowered b).size+3 := by simp [v,s,testState_pc,on]
  rw [show bank.address 0 r=r.val from Nat.zero_add _] at head
  exact ShortBank.appendChecks (ShortBank.oneCheck head (Q := indirect) trivial) (test_run (s := s) rfl head)
    (fixed v rfl rfl p (pc ▸ branch))

theorem FixedPaid.no {r : R} {x : ℤ} {P Q : Memory → Prop} {a b D c}
    (off : ¬0<x) (guard : ∀ m, P m → m r.val=x) (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (f : FixedPaid b D P Q c) : FixedPaid (.ifPos r a b) D P Q (3+c) := by
  refine ⟨Paid.no off guard hc stable f.spec,fun u hu => ?_⟩
  obtain ⟨z,_,physical,_,st,fixed⟩ := f.execution hu
  have on : ¬0<u r.val := (guard u hu) ▸ off
  rw [Executed.no on physical]
  let p := fragment ctl (lowered (.ifPos r a b)) 0
  let s : State := ⟨0,u,false,0,0⟩
  let v := testState r.val (s.pc+(lowered b).size+3) s
  have atP : At p s.pc (fragment ctl (lowered (.ifPos r a b)) s.pc) := At.self _
  obtain ⟨head,branch,back,_⟩ := Returning.if_parts atP
  have pc : v.pc=s.pc+1 := by simp [v,s,testState_pc,on]
  rw [show bank.address 0 r=r.val from Nat.zero_add _] at head
  have first := test_run (s := s) rfl head
  have placed := pc ▸ branch
  have close := ShortBank.appendChecks (ShortBank.oneCheck head (Q := indirect) trivial) first
    (fixed v rfl rfl p placed)
  obtain ⟨y,_,ypc,live,finish⟩ := st v rfl
  have rr := (finish p rfl placed (v.pc+(lowered b).size) le_rfl).run
  have runY : run p (1+Executed.count b u) s=PMF.pure y := by rw [run_add,first,PMF.pure_bind]; exact rr
  exact ShortBank.appendChecks close runY (ShortBank.backFixed (live rfl) (by simpa only [ypc,pc] using back))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
