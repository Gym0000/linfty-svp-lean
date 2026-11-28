import LinftySVP.Layered.Impl.Terminal.RawSlots

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

theorem raw_saveSlot (r : Fin 256) (slot s : ℕ) (m : Memory) (sp : m 244=s) (high : 257 < s) (ne : r.val≠245) :
    let u := evalBlock (Machine.saveSlot slot r) m
    SameOutside ({245,s+slot}:Finset ℕ) m u ∧ u (s+slot)=m r.val := by
  refine ⟨evalBlock_frame ?_,?_⟩
  all_goals simp [Machine.saveSlot,evalBlock,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,
    Finsupp.update_apply,sp,(by omega),ne] <;> omega

abbrev Save := ℕ × Fin 256
def stores (xs : List Save) := xs.flatMap fun e => Machine.saveSlot e.1 e.2
def storeWrites (s : ℕ) (xs : List Save) := insert 245 (xs.map fun e => s+e.1).toFinset

theorem saved {s : ℕ} (xs : List Save) (m : Memory) (sp : m 244=s) (low : 257 < s)
    (valid : ∀ e ∈ xs, e.2.val≠245) (nd : (xs.map Prod.fst).Nodup) :
    let u := evalBlock (stores xs) m
    SameOutside (storeWrites s xs) m u ∧ ∀ e ∈ xs, u (s+e.1)=m e.2.val := by
  induction xs generalizing m with
  | nil => exact ⟨SameOutside.refl _ _,by simp⟩
  | cons e xs ih =>
    have distinct := List.nodup_cons.mp nd
    obtain ⟨f,w⟩ := raw_saveSlot e.2 e.1 s m sp low (valid _ List.mem_cons_self)
    obtain ⟨g,rest⟩ := ih _ ((f 244 (by simp; omega)).trans sp) (fun j h => valid j (List.mem_cons_of_mem _ h)) distinct.2
    rw [show stores (e::xs)=Machine.saveSlot e.1 e.2++stores xs from rfl,Merge.Signed.eval_append]
    refine ⟨(f.union_trans g).mono ?_,?_⟩
    · intro j h; simp [storeWrites] at h ⊢; tauto
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · apply (g _ ?_).trans w
        simp only [storeWrites,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or]
        exact ⟨by omega,fun ⟨t,ht,eq⟩ => distinct.1 (List.mem_map.mpr ⟨t,ht,by omega⟩)⟩
      · have reg := j.2.isLt
        exact (rest j mem).trans (f _ (by
          have ne := valid j (List.mem_cons_of_mem _ mem); simp [ne]; omega))

end LinftySVP.Layered.Main.Impl.Terminal.Termination
