import LinftySVP.Layered.Impl.Terminal.DirectoryHalts
import LinftySVP.Layered.Impl.Terminal.GroupCountRaw

/-! A run of equal physical keys preserves the order of combined IDs. Its
left interval and its right interval can therefore be decoded as distinct
occurrences even before interpreting the label formula. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit Search.Terminal

theorem Sort.Pairs.atIndex {m : Memory} {base : ℕ} {xs : List Radix.Record} (h : Sort.Pairs m base xs)
    (i : Fin xs.length) : m (base+2*i.val) = xs[i.val].key ∧ m (base+2*i.val+1) = xs[i.val].id := by
  induction xs generalizing base with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro h.1 h.2.1
    · simpa [Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2.2 j

theorem Sort.Pairs.drop {m : Memory} {base : ℕ} {xs : List Radix.Record} (h : Sort.Pairs m base xs) (i : ℕ) :
    Sort.Pairs m (base+2*i) (xs.drop i) := by
  induction i generalizing xs base with
  | zero => simpa using h
  | succ i ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2.2

theorem group_order {T p : ℕ} (keys : Fin T → Fin p) {g : List Radix.Record} {k : ℤ}
    (sub : g.Sublist (Radix.rounds p.size (compact keys))) (same : ∀ x ∈ g, x.key=k) :
    g.Pairwise (fun x y => x.id<y.id) ∧ ∀ x ∈ g, 0 ≤ x.id ∧ x.id<(T : ℤ) := by
  have sorted : (compact keys).Pairwise (fun x y => x.id<y.id) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    change (i.val : ℤ)<j.val; exact_mod_cast hij
  have pass := sub.filter (fun r => decide (r.key=k))
  rw [List.filter_eq_self.mpr (fun x h => by simp [same x h]),Radix.rounds_stable] at pass
  refine ⟨(sorted.filter _).sublist pass,?_⟩
  intro x hx
  have mem := (Radix.rounds_perm p.size (compact keys)).mem_iff.mp (sub.subset hx)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨Int.natCast_nonneg _,by change (i.val : ℤ) < (T : ℤ); exact_mod_cast i.isLt⟩

private theorem split_ids (L R : ℕ) (g : List Radix.Record) (order : g.Pairwise fun x y => x.id<y.id)
    (bounds : ∀ x ∈ g, 0≤x.id ∧ x.id<((L+R : ℕ):ℤ)) :
    ∃ (ls : List (Fin L)) (rs : List (Fin R)), g.map Radix.Record.id =
      ls.map (fun i => (i.val : ℤ)) ++ rs.map (fun j => ((L+j.val : ℕ):ℤ)) ∧ GroupCount.leftCount L g=ls.length := by
  induction g with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons x g ih =>
    have bound := bounds x List.mem_cons_self
    obtain ⟨after,ord⟩ := List.pairwise_cons.mp order
    obtain ⟨ls,rs,cat,len⟩ := ih ord (fun t h => bounds t (List.mem_cons_of_mem _ h))
    by_cases left : x.id<(L : ℤ)
    · let i : Fin L := ⟨x.id.toNat,by omega⟩
      have val : (i.val : ℤ)=x.id := Int.toNat_of_nonneg bound.1
      exact ⟨i::ls,rs,by simp [cat,val],by simpa [GroupCount.leftCount,List.filter_cons,left] using congrArg Nat.succ len⟩
    · have empty : g.filter (fun y => decide (y.id<(L : ℤ)))=[] :=
        List.filter_eq_nil_iff.mpr (fun y hy => by have := after y hy; simp; omega)
      have es : ls=[] := List.eq_nil_of_length_eq_zero (by rw [← len]; change (g.filter _).length=0; rw [empty]; rfl)
      subst ls
      let j : Fin R := ⟨x.id.toNat-L,by omega⟩
      have val : ((L+j.val : ℕ):ℤ)=x.id := by dsimp [j]; omega
      exact ⟨[],j::rs,by simpa only [List.map_cons,List.map_nil,List.nil_append,val] using congrArg (List.cons x.id) cat,
        by simp [GroupCount.leftCount,List.filter_cons,left,empty]⟩

theorem group_ids_of_keys {L R p : ℕ} (keys : Fin (L+R) → Fin p) {g : List Radix.Record} {k : ℤ}
    (sub : g.Sublist (Radix.rounds p.size (compact keys))) (same : ∀ x ∈ g, x.key=k) :
    ∃ (ls : List (Fin L)) (rs : List (Fin R)), ls.Nodup ∧ rs.Nodup ∧ g.map Radix.Record.id =
      ls.map (fun i => (i.val : ℤ)) ++ rs.map (fun j => ((L+j.val : ℕ):ℤ)) ∧
        GroupCount.leftCount L g=ls.length ∧ g.length=ls.length+rs.length := by
  obtain ⟨ord,bnd⟩ := group_order keys sub same
  obtain ⟨ls,rs,cat,sz⟩ := split_ids L R g ord bnd
  have nd : (g.map Radix.Record.id).Nodup := List.pairwise_map.mpr (ord.imp (fun {_ _} h => ne_of_lt h))
  rw [cat,List.nodup_append] at nd
  have len := congrArg List.length cat
  exact ⟨ls,rs,nd.1.of_map _,nd.2.1.of_map _,cat,sz,by simpa using len⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory
