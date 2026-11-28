import LinftySVP.Layered.Impl.ReduceBasis.SlideSteps

/-! Bounded slide-loop control. Register 8 carries the remaining tours. The
one-unit exhaustion fee is entered once and cancelled on an early return. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open private ArrayKernel.matches_put from LinftySVP.Layered.Impl.ReduceBasis.ArrayPorts

def controls : Finset ℕ := {8,9,215,216,ctl}
structure View (d : ℕ) where
  area : Finset ℕ
  within : controls ⊆ area
  payload : Change d → List Query → ℕ → Memory → Prop
  stable : ∀ {U qs peak m v}, SameOutside controls m v → payload U qs peak m → payload U qs peak v

def raw {d} (v : View d) (U : Change d) (qs : List Query) (peak : ℕ) (ops fuel : ℤ) (m : Memory) :=
  v.payload U qs peak m ∧ m 216=ops ∧ m 8=fuel
def state {d} (v : View d) (U : Change d) (s : Ledger) (n : ℕ) :=
  raw v U s.calls s.peak (s.ops : ℤ) (n : ℤ)
def tagged {d} (v : View d) (ans : Bool × Change d) (s : Ledger) (n : ℕ) (m : Memory) :=
  state v ans.2 s n m ∧ m 9=(if ans.1 then 1 else 0)

inductive Action | credit | next | stop
def Action.ops : Action → Ops
  | .credit => [.const 215 1,.add 216 216 215]
  | .next => [.const 215 1,.sub 8 8 215]
  | .stop => [.const 215 1,.sub 216 216 215,.const 8 0]
def Action.amount : Action → ℤ → ℤ
  | .credit,z => z+1 | .stop,z => z-1 | .next,z => z
def Action.fuel : Action → ℤ → ℤ
  | .credit,n => n | .stop,_ => 0 | .next,n => n-1

theorem actionPath {d} (view : View d) (a : Action) (U : Change d) (qs : List Query) (peak : ℕ)
    (z n : ℤ) : SlideSteps.Fragment (block a.ops) view.area (raw view U qs peak z n)
      (raw view U qs peak (a.amount z) (a.fuel n)) := by
  let s := Put (Put (fun _ => none) 216 z) 8 n
  have ready : Ready a.ops s := by cases a <;> simp [Action.ops,s,Ready,Access.ready,access,access.bin,after,Put,Named.Op.lower,bank,word]
  apply Fragment.straight a.ops s ready (by cases a <;> simp [Action.ops,Named.Op.lower])
  · rintro m ⟨_,az,an⟩
    exact ArrayKernel.matches_put (ArrayKernel.matches_put (fun _ _ h => by contradiction) az) an
  · rintro m ⟨h,hz,hn⟩
    have frame : SameOutside controls m (evalBlock a.ops m) := by
      apply evalBlock_frame
      cases a <;> simp [Action.ops,writesIn,controls,Named.Op.lower,bank,Op.writeAddress]
    refine ⟨frame.mono view.within,view.stable frame h,?_,?_⟩
    all_goals cases a <;> simp [Action.ops,Action.amount,Action.fuel,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hz,hn]

def withCredit (s : Ledger) : Ledger := {s with ops := s.ops+1}
theorem after_credit {α} (s : Ledger) (r : Run α) : (withCredit s).afterRun r = withCredit (s.afterRun r) := by
  simp [withCredit,Ledger.afterRun,Nat.add_right_comm]

theorem stateReset {d} (v : View d) (U : Change d) (s : Ledger) (n : ℕ) (m : Memory) (h : state v U s n m) :
    state v U s n (m.update ctl 1) := by
  refine ⟨v.stable ((SameOutside.refl controls m).update (by simp [controls]) 1) h.1,?_,?_⟩
  · simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.2.1
  · simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.2.2

def branch : Text := .ifPos 9 (block Action.next.ops) (block Action.stop.ops)
def body (tourText : Text) : Text := .seq tourText branch
def loop (tourText : Text) : Text := .whilePos 8 (body tourText)
def code (tourText : Text) : Text := .seq (block Action.credit.ops) (loop tourText)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
