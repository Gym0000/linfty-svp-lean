import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerHeaders
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitSliceV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds
open private PointerChart.stepBorrowed from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerLoose
open private PointerChart.dead_false PointerChart.merge from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTable

abbrev Hints := ℕ → List (ℕ × Floor)
def hintRow (s : Row) : List (ℕ × Floor) → Row
  | [] => s
  | (r,b)::more =>
    let v := s.reg r
    let w := if b.order ≤ v.floor.order then v else {v with floor := b}
    hintRow (s.set r w) more

def Hints.Valid (hints : Hints) (fp pc : ℕ) (m : Memory) :=
  ∀ r b, (r,b)∈hints pc → r ≤ 256 ∧ b.Valid fp (m r)

private theorem useHints {fp m} (hi : 257 < fp) (s : Row) (ready : Row.Holds fp s m)
    (xs : List (ℕ × Floor)) (extra : ∀ r b, (r,b)∈xs → r ≤ 256 ∧ b.Valid fp (m r)) :
    Row.Holds fp (hintRow s xs) m := by
  induction xs generalizing s with
  | nil => exact ready
  | cons a xs ih =>
    rcases a with ⟨r,b⟩
    obtain ⟨small,new⟩ := extra r b List.mem_cons_self
    apply ih _ _ (fun r' b' mem => extra r' b' (List.mem_cons_of_mem _ mem))
    apply same_reg hi ready small
    have h := reg_valid ready r
    split
    · exact h
    · exact ⟨new,h.2⟩

def hinted (T : Table) (hints : Hints) (pc : ℕ) (o : Instr) :=
  let localTable := fun n => if n=pc then hintRow (T pc) (hints pc) else T n
  T pc==dead || (VisitAccess.allowsTarget (fun n => decide (n≠pc)) pc o && borrowedAt localTable pc o)

private theorem stepHint {fp pc m} (hi : 257 < fp) (T : Table) (hints : Hints) (o : Instr)
    (valid : Row.Holds fp (T pc) m) (extra : hints.Valid fp pc m) (pass : hinted T hints pc o=true) :
    ptrHigh m o ∧ Row.Holds fp (T (o.exec pc m).1) (o.exec pc m).2 := by
  let localTable := fun n => if n=pc then hintRow (T pc) (hints pc) else T n
  rcases Bool.or_eq_true_iff.mp pass with no|step
  · exact False.elim (PointerChart.dead_false (beq_iff_eq.mp no ▸ valid))
  obtain ⟨target,check⟩ := Bool.and_eq_true_iff.mp step
  have res := PointerChart.stepBorrowed hi localTable o (by simpa [localTable] using useHints hi _ valid _ extra) check
  simpa [localTable,(of_decide_eq_true (VisitAccess.actualTarget target m))] using res

def inferHints (P : Program) (entry : Row) (hints : Hints) : Array (Option Row) := Id.run do
  let ops := P.toArray
  let mut mem : Array (Option Row) := Array.replicate (ops.size+1) none
  let mut todo := [(0,entry)]
  for _ in [0:(ops.size+1)*400] do
    let (pc,incoming)::tail := todo | break
    todo := tail
    if inside : pc < mem.size then
      let prev := mem[pc]
      let raw := (prev.map (fun old => PointerChart.merge old incoming)).getD incoming
      if prev != some raw then
        mem := mem.set pc (some raw)
        let row := hintRow raw (hints pc)
        if let some o := ops[pc]? then
          match o with
          | .jmpPos r dst =>
            let v := row.reg r
            if possibleYes v then todo := (dst,row.set r (onYes v))::todo
            if possibleNo v then todo := (pc+1,row)::todo
          | _ => todo := (pc+1,if borrowed row o then registers row else targetRow row o)::todo
  return mem

def hintCandidate (t : Text) (s : Row) (hint : Hints) : Tree :=
  let a := inferHints (fragment ctl (lowered t) 0) s hint
  PointerChart.pack a a.size.size 0 1

theorem hintedFixed {t : Text} {T : Table} {hints : Hints} {fp u w v k} (hi : 257 < fp)
    (det : (fragment ctl (lowered t) 0).all ShortBank.quiet=true)
    (pass : VisitAccess.verifyRows (hinted T hints) 0 (fragment ctl (lowered t) 0)=true)
    (entry : Row.Holds fp (T 0) u)
    (extra : ∀ j x, x∈(run (fragment ctl (lowered t) 0) j (⟨0,u,false,0,0⟩ : State)).support → hints.Valid fp x.pc x.mem)
    (st : Steps w t u v k) : PlacedFixed t u k := by
  apply placeFixed st (indirectOfInvariant (I := fun pc m => Row.Holds fp (T pc) m) det entry ?_ k)
  exact fun reach h fetch => stepHint hi T hints _ h (extra _ _ reach) (by simpa using VisitAccess.atFetch _ pass fetch)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
