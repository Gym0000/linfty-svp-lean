import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryBorrow

/-! Write a statically specified list of registers to successive words of a
caller-owned descriptor, while preserving the inputs for the remaining stores. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideRecord
open Algorithm Structured Kit ArrayKernel MV

def temps : Finset ℕ := {140,143}
def field (i : ℕ) (reg : R) : Ops := [.const 140 (i : ℤ),.add 143 3 140,.store 143 reg]
def code (i : ℕ) : List R → Text
  | [] => .skip
  | b::bs => .seq (block (field i b)) (code (i+1) bs)
def cells (p i n : ℕ) := temps ∪ Finset.Ico (p+i) (p+i+n)

private theorem one (p i : ℕ) (reg : R) (u : Memory) (hp : 257<p) (ptr : u 3=(p : ℤ))
    (free : reg.val∉temps) :
    let v := evalBlock (field i reg) u
    Physical (block (field i reg)) u v ∧ SameOutside (cells p i 1) u v ∧ v (p+i)=u reg.val := by
  intro v
  have loc : ((p : ℤ)+i).toNat=p+i := by omega
  have ne : reg.val≠143 ∧ reg.val≠140 := by simp [temps] at free; tauto
  refine ⟨Physical.blockRun _ _ (by simp [field,Named.Op.lower]),?_,?_⟩
  · apply evalBlock_frame; simp [field,cells,temps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,ptr,loc]
  · simp [v,field,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,loc,ne]

theorem run (regs : List R) (p i : ℕ) (u : Memory) (hp : 257<p) (ptr : u 3=(p : ℤ))
    (free : ∀ r∈regs, r.val∉temps) :
    ∃ v, Physical (code i regs) u v ∧ SameOutside (cells p i regs.length) u v ∧
      ∀ j : Fin regs.length, v (p+i+j.val)=u regs[j].val := by
  induction regs generalizing i u with
  | nil => exact ⟨u,Physical.skip _,SameOutside.refl _ _,fun j => Fin.elim0 j⟩
  | cons r rs ih =>
    let a := evalBlock (field i r) u
    obtain ⟨first,fr,w⟩ := one p i r u hp ptr (free r (by simp))
    have keep (b : R) (safe : b.val∉temps) : a b.val=u b.val :=
      fr _ (by have := b.isLt; simp [cells,safe]; omega)
    obtain ⟨v,rest,fs,read⟩ := ih (i+1) a (keep 3 (by decide) |>.trans ptr) (fun s hs => free s (by simp [hs]))
    have sup₁ : cells p i 1 ⊆ cells p i (r::rs).length := by
      intro t h; rcases Finset.mem_union.mp h with h|h
      · exact Finset.mem_union_left _ h
      · apply Finset.mem_union_right; simp at h ⊢; omega
    have sup₂ : cells p (i+1) rs.length ⊆ cells p i (r::rs).length := by
      intro t h; rcases Finset.mem_union.mp h with h|h
      · exact Finset.mem_union_left _ h
      · apply Finset.mem_union_right; simp at h ⊢; omega
    refine ⟨v,first.seq rest,(fr.mono sup₁).trans (fs.mono sup₂),?_⟩
    intro j; refine Fin.cases ?_ (fun k => ?_) j
    · simpa using (fs _ (by simp [cells,temps]; omega)).trans w
    · have eq := (read k).trans (keep rs[k] (free _ (List.mem_cons_of_mem _ (List.getElem_mem ..))))
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideRecord
