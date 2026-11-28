import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTransfer
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFetchV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPlacement

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds

private def meet (a b : Value) : Value :=
  ⟨if a.floor.order≤b.floor.order then a.floor else b.floor,
    if a.tag=b.tag then a.tag else .any,
    (a.nullable || a.floor==.scratch) && (b.nullable || b.floor==.scratch)⟩

private def merge (prev incoming : Row) : Row :=
  prev.filterMap fun (k,a) =>
    let more := meet a (incoming.read k)
    if more={} then none else some (k,more)

def dead : Row := [(0,literal 0),(0,literal 1)]

private theorem dead_false {fp m} (h : Row.Holds fp dead m) : False := by
  have zero := (h 0 (literal 0) (by decide) (by decide)).2.1
  have one := (h 0 (literal 1) (by decide) (by decide)).2.1
  change m (loc fp 0)=0 at zero
  change m (loc fp 0)=1 at one
  omega

/-- Finite analysis used to propose a table. Only the subsequent static
instruction and successor checks are consumed by the proof. -/
def infer (P : Program) (entry : Row) : Array (Option Row) := Id.run do
  let ops := P.toArray
  let mut mem : Array (Option Row) := Array.replicate (ops.size+1) none
  let mut todo := [(0,entry)]
  for _ in [0:(ops.size+1)*400] do
    let (pc,incoming)::tail := todo | break
    todo := tail
    if h : pc < mem.size then
      let prev := mem[pc]
      let row := (prev.map (fun old => merge old incoming)).getD incoming
      if prev != some row then
        mem := mem.set pc (some row)
        if let some o := ops[pc]? then
          match o with
          | .jmpPos r dst =>
            let v := row.reg r
            if possibleYes v then todo := (dst,row.set r (onYes v))::todo
            if possibleNo v then todo := (pc+1,row)::todo
          | _ => todo := (pc+1,targetRow row o)::todo
  return mem

inductive Tree | leaf (r : Row) | fork (even odd : Tree)
  deriving Lean.ToExpr

def Tree.read : Tree → Table
  | .leaf row,_ => row
  | .fork even odd,i => if i%2=0 then even.read (i/2) else odd.read (i/2)

def pack (a : Array (Option Row)) : ℕ → ℕ → ℕ → Tree
  | 0,p,_ => .leaf ((a[p]?.join).getD dead)
  | n+1,p,stride => .fork (pack a n p (2*stride)) (pack a n (p+stride) (2*stride))

def guarded (T : Table) (pc : ℕ) (o : Instr) := T pc==dead || checkAt T pc o

private theorem reachedCheck {P : Program} {T : Table} {pc i fp m}
    (ok : VisitAccess.verifyRows (guarded T) 0 P=true) (valid : Row.Holds fp (T pc) m)
    (fetch : P[pc]?=some i) : checkAt T pc i=true := by
  have check : guarded T pc i=true := by simpa using VisitAccess.atFetch P ok fetch
  rcases Bool.or_eq_true_iff.mp check with killed|yes
  · exact False.elim (dead_false (beq_iff_eq.mp killed ▸ valid))
  · exact yes

theorem atState {P : Program} {T : Table} {fp : ℕ} (hi : 257<fp)
    (det : P.all ShortBank.quiet=true) (ok : VisitAccess.verifyRows (guarded T) 0 P=true)
    {s : State} (entry : Row.Holds fp (T s.pc) s.mem) {k v} (reach : v∈(run P k s).support) :
    Row.Holds fp (T v.pc) v.mem :=
  VisitAccess.invariant (I := fun pc m => Row.Holds fp (T pc) m) det entry
    (fun _ _ _ _ h o hit => (step_checked T hi h o (reachedCheck ok h hit)).2) k v reach

theorem indirectOfInvariant {P : Program} {s : State} {I : ℕ → Memory → Prop}
    (det : P.all ShortBank.quiet=true) (entry : I s.pc s.mem)
    (step : ∀ {j x o}, x∈(run P j s).support → I x.pc x.mem → P[x.pc]?=some o →
      ptrHigh x.mem o ∧ I (o.exec x.pc x.mem).1 (o.exec x.pc x.mem).2) (k : ℕ) :
    AtSteps P k s indirect := by
  intro j _ x reach _ i fetch
  have seen := VisitAccess.invariant det entry (fun _ _ h _ v _ f => (step h v f).2) j x reach
  have high := (step reach seen fetch).1
  have quiet := List.all_eq_true.mp det i (List.mem_of_getElem? fetch)
  cases i <;> first | trivial | exact ConditionBank.high (by simp only [ptrHigh] at high; omega)

theorem tableRun {t : Text} {T : Table} {fp u w v k} (hi : 257<fp)
    (det : (fragment ctl (lowered t) 0).all ShortBank.quiet=true)
    (ok : VisitAccess.verifyRows (guarded T) 0 (fragment ctl (lowered t) 0)=true)
    (entry : Row.Holds fp (T 0) u) (st : Steps w t u v k) :
    PlacedFixed t u k ∧ Row.Holds fp (T (lowered t).size) v := by
  let P := fragment ctl (lowered t) 0
  let s : State := ⟨0,u,false,0,0⟩
  obtain ⟨x,mem,pc,on,runX⟩ := st s rfl
  have finished := (runX P rfl (At.self _) (lowered t).size (by simp [s])).run
  have ret := atState hi det ok entry (s := s) (v := x) (k := k) (by rw [finished]; simp)
  refine ⟨placeFixed st (indirectOfInvariant (I := fun pc m => Row.Holds fp (T pc) m) det entry ?_ k),
    by simpa only [show x.pc=(lowered t).size by simpa [s] using pc,mem] using ret⟩
  exact fun _ h fetch => step_checked T hi h _ (reachedCheck ok h fetch)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
