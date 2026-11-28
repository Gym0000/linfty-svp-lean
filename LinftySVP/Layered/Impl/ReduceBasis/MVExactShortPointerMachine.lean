import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerValue

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm

abbrev Row := List (ℕ × Value)
def loc (fp k : ℕ) := if k≤256 then k else fp+(k-257)
def Row.read (s : Row) (k : ℕ) : Value := (s.lookup k).getD {}
def Row.reg (s : Row) (r : ℕ) : Value := if r≤256 then s.read r else {}
def Row.Holds (fp : ℕ) (s : Row) (m : Memory) : Prop :=
  ∀ k v, (k,v)∈s → k<353 → v.Valid fp (m (loc fp k))

private theorem lookup_mem {s : Row} {k : ℕ} {v : Value} (eq : s.lookup k=some v) : (k,v)∈s := by
  induction s with
  | nil => contradiction
  | cons head xs ih =>
    obtain ⟨a,b⟩ := head
    by_cases yes : k=a
    · subst a
      simp [(by simpa [List.lookup] using eq)]
    · have diff : (k==a)=false := beq_eq_false_iff_ne.mpr yes
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,diff] using eq))

theorem read_valid {fp m s} (h : Row.Holds fp s m) {k : ℕ} (small : k<353) :
    (Row.read s k).Valid fp (m (loc fp k)) := by
  unfold Row.read
  cases eq : s.lookup k with
  | none => exact valid_empty .. 
  | some v => exact h k v (lookup_mem eq) small

theorem reg_valid {fp m s} (h : Row.Holds fp s m) (r : ℕ) : (Row.reg s r).Valid fp (m r) := by
  unfold Row.reg
  split
  · rename_i bound; simpa [loc,bound] using read_valid h (show r<353 by omega)
  · exact valid_empty ..

def Row.set (s : Row) (k : ℕ) (v : Value) : Row :=
  let kept := s.filter (fun p => p.1 != k)
  if v={} then kept else (k,v)::kept

private theorem loc_inj {fp i j : ℕ} (h : 257<fp) : loc fp i=loc fp j ↔ i=j := by
  unfold loc; split <;> split <;> omega

theorem write_at {fp s m k v z} (hi : 257<fp) (old : Row.Holds fp s m) (val : Value.Valid fp v z) :
    Row.Holds fp (Row.set s k v) (m.update (loc fp k) z) := by
  intro j a member bound
  unfold Row.set at member
  split at member
  · have pair := List.mem_filter.mp member
    simpa [Finsupp.update_apply,(loc_inj hi).not.mpr (by simpa using pair.2)] using old j a pair.1 bound
  · rcases List.mem_cons.mp member with eq|hit
    · cases eq; simpa using val
    · have pair := List.mem_filter.mp hit
      simpa [Finsupp.update_apply,(loc_inj hi).not.mpr (by simpa using pair.2)] using old j a pair.1 bound

theorem write_reg {fp s m k v z} (hi : 257<fp) (old : Row.Holds fp s m) (small : k≤256)
    (val : Value.Valid fp v z) : Row.Holds fp (Row.set s k v) (m.update k z) := by
  simpa [loc,small] using write_at (k := k) hi old val

theorem same_reg {fp s m k v} (hi : 257<fp) (old : Row.Holds fp s m) (small : k≤256)
    (val : Value.Valid fp v (m k)) : Row.Holds fp (Row.set s k v) m := by
  simpa using write_reg hi old small val

def Row.supplies (s t : Row) := t.all (fun kv => (s.read kv.1).provides kv.2)

theorem row_weaken {fp s t m} (hi : 257<fp) (holds : Row.Holds fp s m) (pass : Row.supplies s t=true) :
    Row.Holds fp t m :=
  fun k v mem small => Value.weaken hi (read_valid holds small) (List.all_eq_true.mp pass (k,v) mem)

def slot (v : Value) : Option ℕ := match v.tag with
  | .frame k => if 0≤k ∧ k<96 then some (257+k.toNat) else none
  | _ => none

private theorem slot_valid {fp : ℕ} {v : Value} {z : ℤ} {i : ℕ} (h : v.Valid fp z) (hit : slot v=some i) :
    i<353 ∧ z.toNat=loc fp i ∧ fp≤z.toNat := by
  have tag := h.2.1
  unfold slot at hit
  split at hit
  · rename_i k eq
    split at hit
    · obtain rfl := Option.some.inj hit
      rw [eq] at tag
      change z=fp+k at tag
      simp only [loc]; split <;> omega
    · contradiction
  · contradiction

def fetched (s : Row) (p : ℕ) :=
  match slot (s.reg p) with | some i => s.read i | none => {}

theorem fetched_valid {fp s m} (h : Row.Holds fp s m) (p : ℕ) :
    (fetched s p).Valid fp (m (m p).toNat) := by
  unfold fetched
  cases e : slot (s.reg p) with
  | none => exact valid_empty ..
  | some i =>
    obtain ⟨bound,ptr,_⟩ := slot_valid (reg_valid h p) e
    rw [ptr]; exact read_valid h bound

def storeRow (s : Row) (p a : ℕ) := match slot (s.reg p) with
  | some i => s.set i (s.reg a)
  | none => s

def storeOK (s : Row) (p : ℕ) := (slot (s.reg p)).isSome || (s.reg p).floor==.scratch

theorem store_valid {fp s m} (hi : 257<fp) (h : Row.Holds fp s m) (p a : ℕ) (ok : storeOK s p=true) :
    Row.Holds fp (storeRow s p a) (m.update (m p).toNat (m a)) ∧ 257<(m p).toNat := by
  unfold storeRow
  have ptr := reg_valid h p
  cases e : slot (s.reg p) with
  | some i =>
    obtain ⟨_,atI,above⟩ := slot_valid ptr e
    exact ⟨atI ▸ write_at hi h (reg_valid h a),by omega⟩
  | none =>
    have far : (s.reg p).floor=.scratch := by simpa [storeOK,e] using ok
    have addr := ptr.1
    rw [far] at addr
    change (fp:ℤ)+96 ≤ m p at addr
    refine ⟨?_,by omega⟩
    intro k v hit small
    have ne : loc fp k≠(m p).toNat := by unfold loc; split <;> omega
    simpa [Finsupp.update_apply,ne] using h k v hit small

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
