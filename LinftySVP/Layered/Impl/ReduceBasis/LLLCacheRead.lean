import LinftySVP.Layered.Impl.ReduceBasis.LLLCacheBuild

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Kit ArrayKernel C5 Preprocessing

private def readRow {d} (s : Store) (p : ℕ) (r : BadPair.Row d) :=
  s p=some (r.second.val : ℤ) ∧ Known s (p+1) r.previous ∧ Known s (p+3) r.current ∧ Known s (p+5) r.cross

private theorem pack_holds {d} (s : Store) (p : ℕ) (r : BadPair.Row d) : readRow (pack p r s) p r := by
  simp (disch := omega) [readRow,Known,pack,putPair,Put,Function.update_apply,ite_eq_right]

private theorem pack_before {d} (s : Store) (p : ℕ) (r : BadPair.Row d) {x : ℕ} (h : x<p) :
    pack p r s x=s x := by simp (disch := omega) [pack,putPair,Put,Function.update_apply,ite_eq_right]

private theorem stage_holds {m d} (B : Mat m d) (base : ℕ) (bg : Store) (n : ℕ) (hn : n≤d-1)
    (i : Fin (d-1)) (hi : i.val<n) : readRow (stage B base bg n) (base+7*i.val) (row B i) := by
  induction n with
  | zero => omega
  | succ k ih =>
    let j : Fin (d-1) := ⟨k,hn⟩
    rw [show stage B base bg (k+1)=_ from stage_succ B base bg j]
    by_cases eq : i=j
    · subst i; exact pack_holds .. 
    · have prev : i.val<k := by have ex : i.val≠k := fun e => eq (Fin.ext e); omega
      have keep (x : ℕ) (hx : x<base+7*k) := pack_before (stage B base bg k) (base+7*k) (row B j) hx
      simpa (disch := omega) [readRow,Known,show j.val=k from rfl,keep] using ih (by omega) prev

private theorem cache_iff {d} (rs : List (BadPair.Row d)) (p : ℕ) (m : Memory) :
    BadPair.Cached p rs m ↔ ∀ i : Fin rs.length, BadPair.CacheRow (p+7*i.val) rs[i.val] m := by
  induction rs generalizing p with
  | nil => simp [BadPair.Cached]
  | cons r rs ih =>
    constructor
    · rintro ⟨head,tail⟩ i; cases i using Fin.cases with
      | zero => simpa using head
      | succ i =>
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (ih (p+7)).mp tail i
    · intro H
      refine ⟨by simpa using H 0,(ih (p+7)).mpr ?_⟩
      intro i
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H i.succ

theorem cached {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (B : Mat m d)
    (bg : Store) (mem : Memory) (a : Gram.Data m d)
    (out : Represents ((Gram.layout p m d hp (stage B base bg (d-1))).store h a.grid) mem) :
    BadPair.Cached base (BadPair.rows B) mem := by
  classical
  let state := stage B base bg (d-1)
  let l := Gram.layout p m d hp state
  have get (x : ℕ) (hx : base≤x) (z : ℤ) (hz : state x=some z) : mem x=z := by
    apply out x z
    have ex := outside hp x (sep.trans hx)
    have no : ¬∃ f, l.physical f=x := by
      rintro ⟨f,eq⟩; apply ex.2 f; cases f <;> exact eq
    change l.store h a.grid x=some z
    simp only [Layout.store,dite_eq_right no,finish,if_neg ex.public]
    exact hz
  rw [rows_eq,cache_iff]
  intro j
  let i : Fin (d-1) := ⟨j.val,by simpa using j.isLt⟩
  obtain ⟨tag,⟨on,od⟩,⟨nn,nd⟩,⟨cn,cd⟩⟩ := stage_holds B base bg (d-1) le_rfl i i.isLt
  simp only [List.getElem_ofFn]
  exact ⟨get _ (by omega) _ tag,⟨get _ (by omega) _ on,get _ (by omega) _ od⟩,
    ⟨get _ (by omega) _ nn,get _ (by omega) _ nd⟩,⟨get _ (by omega) _ cn,get _ (by omega) _ cd⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
