import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel

/-- Fixed-register destinations for deterministic code without a loop or an
indirect store. A load can read any address and changes only its destination. -/
def flatOp : I → Option ℕ
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ | .load d _ => some d.val
  | .store _ _ | .fairBit _ => none
def flatWrites : Text → Option (Finset ℕ)
  | .skip => some ∅
  | .atom o => (flatOp o).map fun i => {i}
  | .seq a b => do return (← flatWrites a) ∪ (← flatWrites b)
  | .ifPos _ a b => do return insert ctl ((← flatWrites a) ∪ (← flatWrites b))
  | .whilePos _ _ => none

private theorem flatInstruction {o : I} {i : ℕ} (ok : flatOp o=some i) (m : Memory) :
    ∃ u, Physical (.atom o) m u ∧ SameOutside {i} m u := by
  cases o <;> simp [flatOp] at ok <;> subst i
  all_goals refine ⟨_,Physical.instruction _ m (by simp [Named.Op.lower]),?_⟩
  all_goals
    simp [Named.Op.lower,bank,Op.eval]
    exact (SameOutside.refl _ _).update (Finset.mem_singleton_self _) _

theorem flat_path (t : Text) {W : Finset ℕ} (ok : flatWrites t=some W) (m : Memory) :
    ∃ u, Physical t m u ∧ SameOutside W m u := by
  induction t generalizing W m with
  | skip => obtain rfl : W=∅ := (Option.some.inj ok).symm; exact ⟨m,Physical.skip _,SameOutside.refl _ _⟩
  | atom o =>
    cases h : flatOp o with
    | none => simp [flatWrites,h] at ok
    | some i =>
      obtain rfl : W={i} := by simpa [flatWrites,h,eq_comm] using ok
      exact flatInstruction h m
  | seq a b ia ib =>
    cases ha : flatWrites a with
    | none => simp [flatWrites,ha] at ok
    | some A =>
      cases hb : flatWrites b with
      | none => simp [flatWrites,ha,hb] at ok
      | some B =>
        obtain rfl : W=A∪B := by simpa [flatWrites,ha,hb,eq_comm] using ok
        obtain ⟨u,x,fa⟩ := ia ha m
        obtain ⟨v,y,fb⟩ := ib hb u
        exact ⟨v,x.seq y,(fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)⟩
  | ifPos r a b ia ib =>
    cases ha : flatWrites a with
    | none => simp [flatWrites,ha] at ok
    | some A =>
      cases hb : flatWrites b with
      | none => simp [flatWrites,ha,hb] at ok
      | some B =>
        obtain rfl : W=insert ctl (A∪B) := by simpa [flatWrites,ha,hb,eq_comm] using ok
        by_cases pos : 0 < m r.val
        · obtain ⟨u,x,fa⟩ := ia ha m
          exact ⟨u,Physical.yes pos x,fa.mono (Finset.subset_union_left.trans (Finset.subset_insert ..))⟩
        · obtain ⟨u,y,fb⟩ := ib hb m
          exact ⟨_,Physical.no pos y,(fb.mono (Finset.subset_union_right.trans (Finset.subset_insert ..))).update
            (Finset.mem_insert_self ..) 1⟩
  | whilePos => simp [flatWrites] at ok

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
