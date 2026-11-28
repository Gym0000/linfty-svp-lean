import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPaid
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceSpan

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel SlideSteps ReturningHorizonBounds
open Constructors Resources ResourceRulesReturning
open private ShortBank.appendChecks ShortBank.oneCheck from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceSpan

def directOp : Instr → Bool
  | .load .. | .store .. | .randBit .. | .halt => false
  | _ => true

theorem fixedOfDirect {t : Text} (direct : (fragment ctl (lowered t) 0).all directOp=true)
    (P : Memory → Prop) : sourceFixed t P := by
  intro u _ j _ x _ _ i fetch
  have ok := List.all_eq_true.mp direct i (List.mem_of_getElem? fetch)
  cases i <;> trivial

private theorem backFixed {p : Program} {s : State} {target} (live : s.halted=false)
    (placed : At p s.pc [.const ctl 1,.jmpPos ctl target]) : AtSteps p 2 s indirect :=
  transferAccess live placed trivial trivial

private theorem closedLoop {r : R} {body : Text} {m : Memory} (off : ¬0 < m r.val) :
    PlacedFixed (.whilePos r body) m 3 := by
  rintro s rfl live p placed
  let x := testState r.val (s.pc+3) s
  have pc : x.pc=s.pc+1 := by simp [x,testState_pc,off]
  obtain ⟨head,back,_,_⟩ := At.whileParts placed
  rw [show bank.address 0 r=r.val from Nat.zero_add _] at head
  exact ShortBank.appendChecks (a := 1) (b := 2) (ShortBank.oneCheck head (Q := indirect) trivial)
    (test_run live head) (backFixed (s := x) rfl (pc ▸ back))

private theorem continueLoop {w r body m u i j} (on : 0 < m r.val) (st : Steps w body m u i)
    (piece : PlacedFixed body m i) (more : PlacedFixed (.whilePos r body) (u.update ctl 1) j) :
    PlacedFixed (.whilePos r body) m (1+i+2+j) := by
  rintro s rfl live p placed
  let x := testState r.val (s.pc+3) s
  have pc : x.pc=s.pc+3 := by simp [x,testState_pc,on]
  obtain ⟨y,mem,ypc,yl,runY⟩ := st x rfl
  let z := transfer ctl s.pc y
  obtain ⟨head,_,block,back⟩ := At.whileParts placed
  rw [show bank.address 0 r=r.val from Nat.zero_add _] at head
  have bodyAt := pc ▸ block
  have source := (runY p rfl bodyAt (x.pc+(lowered body).size) le_rfl).run
  have backAt : At p y.pc [.const ctl 1,.jmpPos ctl s.pc] := by simpa only [ypc,pc] using back
  have all₁ := ShortBank.appendChecks (ShortBank.oneCheck head (Q := indirect) trivial) (test_run live head)
    (piece x rfl rfl p bodyAt)
  have run₁ : run p (1+i) s=PMF.pure y := by rw [run_add,test_run live head,PMF.pure_bind]; exact source
  have all₂ := ShortBank.appendChecks all₁ run₁ (backFixed (yl rfl) backAt)
  have run₂ : run p (1+i+2) s=PMF.pure z := by
    rw [run_add,run₁,PMF.pure_bind]; exact run_transfer _ _ _ _ (yl rfl) backAt
  exact ShortBank.appendChecks all₂ run₂ (more z (by simp [z,mem]) rfl p (by simpa [z] using placed))

theorem FixedPaid.widen {t A P Q c P' Q' c'} (f : FixedPaid t A P Q c)
    (before : ∀ u, P' u → P u) (after : ∀ u, Q u → Q' u) (fee : c≤c') :
    FixedPaid t A P' Q' c' := ⟨f.spec.widen before after fee,fun u h => f.fixed u (before u h)⟩

theorem FixedPaid.done {r : R} {x : ℤ} {P Q : Memory → Prop} {D t} (off : ¬0<x)
    (guard : ∀ m, P m → m r.val=x) (hc : ctl∈D) (stable : ∀ m, P m → Q (m.update ctl 1)) :
    FixedPaid (.whilePos r t) D P Q 3 := by
  refine ⟨Paid.done off guard hc stable,?_⟩
  intro m h
  obtain ⟨cap,width⟩ := (MV.Physical.control 3 x).fits_window
  have stopped := Steps.whileDone (body := t) (w := (MV.Physical.control 3 x).window)
    ((guard m h) ▸ off) cap ((guard m h) ▸ width)
  rw [Executed.of_steps stopped]
  exact closedLoop (body := t) ((guard m h) ▸ off) _ rfl rfl _ (At.self _)

theorem FixedPaid.more {r : R} {x : ℤ} {D t} {P Q S : Memory → Prop} {c d}
    (pos : 0<x) (guard : ∀ m, P m → m r.val=x) (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (f : FixedPaid t D P Q c) (g : FixedPaid (.whilePos r t) D Q S d) :
    FixedPaid (.whilePos r t) D P S (3+c+d) := by
  refine ⟨Paid.more pos guard hc stable f.spec g.spec,fun m pre => ?_⟩
  obtain ⟨u,_,head,mid,st,left⟩ := f.execution pre
  obtain ⟨z,_,tail,_,_,right⟩ := g.execution (stable u mid)
  have on : 0 < m r.val := (guard m pre) ▸ pos
  rw [Executed.whileMore on head tail,show 3+Executed.count t m=1+Executed.count t m+2 by omega]
  exact continueLoop on st left right _ rfl rfl _ (At.self _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
