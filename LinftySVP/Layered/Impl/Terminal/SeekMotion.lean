import LinftySVP.Layered.Impl.Terminal.RemainingPairs
import LinftySVP.Layered.Impl.Terminal.SeekTransfer

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Model Kit Termination
variable {w : Window} {n L R : ℕ}

inductive Motion (d : GroupView w n L R) (i k : ℕ) (m : Memory) : Prop
  | found (ticket : Ticket d i k m) (hi : i < d.lefts.length) (r : Fin R)
      (addr : Addresses d.tables.spill (d.lhs+d.lefts[i].val*d.stride) (d.rhs+r.val*d.stride) m)
      (nextBound : k+1 ≤ d.maxRank)
      (pairs : d.pairsFrom i k=(d.lefts[i],r)::d.pairsFrom i (k+1)) : Motion d i k m
  | moved (j rank : ℕ) (leftBound : j ≤ d.lefts.length) (rankBound : rank ≤ d.maxRank)
      (cur : Cursor d j rank m) (pairs : d.pairsFrom i k=d.pairsFrom j rank)
      (less : d.potential j rank+1 ≤ d.potential i k) : Motion d i k m

theorem Motion.control {d : GroupView w n L R} {i k : ℕ} {m : Memory} (h : Motion d i k m) : Motion d i k (m.update ctl 1) := by
  cases h with
  | found t hi r a e ps => exact .found t.control hi r (addressed_control a d.tables.low) e ps
  | moved j rank a b c p l => exact .moved j rank a b c.control p l

theorem Motion.hit {d : GroupView w n L R} {i k : ℕ} {m : Memory} (t : Ticket d i k m) (hi : i < d.lefts.length) (r : Fin R)
    (rank : d.rightAt d.lefts[i] k=some r) (ok : d.accepts d.lefts[i] r=true)
    (a : Addresses d.tables.spill (d.lhs+d.lefts[i].val*d.stride) (d.rhs+r.val*d.stride) m) (next : k+1 ≤ d.maxRank) :
    Motion d i k m := .found t hi r a next (at_report d hi rank ok)

theorem Motion.pass {d : GroupView w n L R} {i k : ℕ} {m : Memory} (light : d.light=true) (hi : i < d.lefts.length)
    (kr : k < d.rights.length) (r : Fin R) (rank : d.rightAt d.lefts[i] k=some r) (no : d.accepts d.lefts[i] r=false)
    (cur : Cursor d i (k+1) m) : Motion d i k m :=
  .moved i (k+1) hi.le (by simpa [maxRank,light] using kr) cur (at_reject d hi rank no) (potential_skip d hi light kr)

theorem Motion.next {d : GroupView w n L R} {i k : ℕ} {m : Memory} (hi : i < d.lefts.length) (valid : k ≤ d.maxRank)
    (none_ : (d.candidates d.lefts[i]).length ≤ k) (cur : Cursor d (i+1) 0 m) : Motion d i k m :=
  .moved (i+1) 0 hi (Nat.zero_le _) cur (at_row_end d hi none_) (potential_next d hi valid)

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
