import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm Structured Kit ReturningHorizonBounds
open private PointerChart.dead_false PointerChart.merge from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTable

/-- A write through a borrowed pointer of unknown position may invalidate
frame facts. It still preserves the abstract contents of the register bank. -/
def registers (s : Row) : Row := s.filter (fun p => decide (p.1 ≤ 256))

def borrowed (s : Row) : Instr → Bool
  | .store p _ => !storeOK s p && decide (3 ≤ (s.reg p).floor.order)
  | _ => false

def borrowedAt (T : Table) (pc : ℕ) (o : Instr) :=
  T pc==dead || if borrowed (T pc) o then (registers (T pc)).supplies (T (pc+1)) else checkAt T pc o

private theorem stepBorrowed {fp pc m} (hi : 257 < fp) (T : Table) (o : Instr)
    (h : Row.Holds fp (T pc) m) (test : borrowedAt T pc o=true) :
    ptrHigh m o ∧ Row.Holds fp (T (o.exec pc m).1) (o.exec pc m).2 := by
  rcases Bool.or_eq_true_iff.mp test with nope|legal
  · exact False.elim (PointerChart.dead_false (beq_iff_eq.mp nope ▸ h))
  split at legal
  · rename_i used
    cases o <;> try contradiction
    rename_i p a
    have far := Floor.weaken (b := .address) hi (of_decide_eq_true (Bool.and_eq_true_iff.mp used).2) (reg_valid h p).1
    change 258 ≤ m p at far
    refine ⟨by change 257 < (m p).toNat; omega,row_weaken hi ?_ legal⟩
    intro k v member small
    obtain ⟨hit,low⟩ := List.mem_filter.mp member
    have reg : k ≤ 256 := of_decide_eq_true low
    have ne : loc fp k≠(m p).toNat := by simp only [loc,reg,ite_true]; omega
    simpa [FasterSVP.RAM.Instr.exec,Finsupp.update_apply,ne] using h k v hit small
  · exact step_checked T hi h o legal

def inferBorrowed (P : Program) (entry : Row) : Array (Option Row) := Id.run do
  let ops := P.toArray
  let mut mem : Array (Option Row) := Array.replicate (ops.size+1) none
  let mut todo := [(0,entry)]
  for _ in [0:(ops.size+1)*400] do
    let (pc,incoming)::tail := todo | break
    todo := tail
    if inside : pc < mem.size then
      let prev := mem[pc]
      let row := (prev.map (fun old => PointerChart.merge old incoming)).getD incoming
      if prev != some row then
        mem := mem.set pc (some row)
        if let some o := ops[pc]? then
          match o with
          | .jmpPos r dst =>
            let v := row.reg r
            if possibleYes v then todo := (dst,row.set r (onYes v))::todo
            if possibleNo v then todo := (pc+1,row)::todo
          | _ => todo := (pc+1,if borrowed row o then registers row else targetRow row o)::todo
  return mem

theorem borrowedFixed {t : Text} {T : Table} {fp u w v k} (hi : 257 < fp)
    (det : (fragment ctl (lowered t) 0).all ShortBank.quiet=true)
    (ok : VisitAccess.verifyRows (borrowedAt T) 0 (fragment ctl (lowered t) 0)=true)
    (entry : Row.Holds fp (T 0) u) (st : Steps w t u v k) : PlacedFixed t u k := by
  apply placeFixed st (indirectOfInvariant (I := fun pc m => Row.Holds fp (T pc) m) det entry ?_ k)
  exact fun _ h fetch => stepBorrowed hi T _ h (by simpa using VisitAccess.atFetch _ ok fetch)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
