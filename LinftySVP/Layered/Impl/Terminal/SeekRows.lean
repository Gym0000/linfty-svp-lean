import LinftySVP.Layered.Impl.Terminal.SeekFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Search

variable {w : Window} {n L R : ℕ}
def maxRank (d : GroupView w n L R) := if d.light then d.rights.length else R

noncomputable def rightAt (d : GroupView w n L R) (l : Fin L) (k : ℕ) :=
  if d.light then d.rights[k]?
  else ((buildPackedRecordQueryTree (Heavy.Builder.records d.rightMask d.rights)).query (upperClass (d.leftMask l)))[k]?

inductive Action (d : GroupView w n L R) (i k : ℕ) (m : Memory) : Prop
  | found (ticket : Ticket d i k m) (hi : i < d.lefts.length) (r : Fin R) (correct : d.rightAt d.lefts[i] k=some r)
      (addr : Addresses d.tables.spill (d.lhs+d.lefts[i].val*d.stride) (d.rhs+r.val*d.stride) m)
      (nextBound : k+1 ≤ d.maxRank) : Action d i k m
  | skip (light : d.light=true) (right : k < d.rights.length) (next : Cursor d i (k+1) m) : Action d i k m
  | advance (next : Cursor d (i+1) 0 m) : Action d i k m

structure Bounds (d : GroupView w n L R) : Prop where
  lower : d.tables.spill+44 ≤ d.storage.records
  records : d.storage.records+2*d.stop ≤ d.storage.masks
  masks : d.storage.masks+(L+R) ≤ d.tables.counts
  count : d.tables.counts+(n+1)*2^n ≤ d.storage.offsets
  width : 2*2^n ≤ w.hi
  top : d.top ≤ w.hi
  both : d.tables.counts < w.hi

theorem bounds (d : GroupView w n L R) : Bounds d := by
  have co := d.tables.countEnd
  have oi := d.storage.offsetEnd
  have top := d.tables.linkEnd
  rw [d.dimension] at co top
  have pw : 0 < 2^n := Nat.two_pow_pos _
  have slots : 2^n ≤ (n+1)*2^n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have il : d.storage.ids ≤ d.tables.links := (Nat.le_add_right ..).trans d.tables.idSpace
  have m := d.tables.afterMasks
  rw [d.leftCount] at m
  exact ⟨d.tables.before,d.storage.recordEnd,by omega,co,by omega,top,by omega⟩

theorem left_word (d : GroupView w n L R) (id : Fin L) : id.val ≤ w.hi ∧ d.lhs+id.val*d.stride ≤ w.hi := by
  have b := d.bounds
  have cap := b.both; have array := b.masks; have fit := d.leftRoom
  have mul := Nat.mul_le_mul_right d.stride id.isLt.le
  exact ⟨by have := id.isLt; omega,by omega⟩

theorem right_word (d : GroupView w n L R) (id : Fin R) : id.val ≤ w.hi ∧ d.rhs+id.val*d.stride ≤ w.hi := by
  have b := d.bounds
  have cap := b.both; have array := b.masks; have fit := d.rightRoom
  have mul := Nat.mul_le_mul_right d.stride id.isLt.le
  exact ⟨by have := id.isLt; omega,by omega⟩

theorem Cursor.advanced {d : GroupView w n L R} {i k : ℕ} {m : Memory} (c : Cursor d i k m) :
    Advanced d.tables.spill (d.first+i) (d.position k) m := ⟨c.row,c.savedRow,c.position,c.savedPosition⟩

theorem Advanced.keep {s i k : ℕ} {m u : Memory} (h : Advanced s i k m)
    (eqn : ∀ r ∈ ({140,141,s+24,s+25}:Finset ℕ), u r=m r) : Advanced s i k u :=
  ⟨(eqn _ (by simp)).trans h.left,(eqn _ (by simp)).trans h.savedLeft,(eqn _ (by simp)).trans h.rank,
    (eqn _ (by simp)).trans h.savedRank⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
