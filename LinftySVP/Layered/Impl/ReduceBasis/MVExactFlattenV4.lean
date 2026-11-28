import LinftySVP.Layered.Impl.ReduceBasis.MVExactFlattenWalkV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def flatOpen : List Text := [SlideWorkspace.move 76 11,SlideWorkspace.move 77 11,
  SlideWorkspace.move 78 56,SlideWorkspace.get 78 234]
def flatOpenWrites (fp : ℕ) : Finset ℕ := {152,155,234,fp+76,fp+77,fp+78}
def flatInputs (fp first dst : ℕ) := [reg 14 fp,field fp 74 5,field fp 56 first,field fp 11 dst]
def flatWrites (fp dst last : ℕ) := flatOpenWrites fp ∪ walkWrites fp dst last ∪ {152,155,fp+11}

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold flatInputs; slide_read_sources <;> apply (park_scalar ..).mpr <;> simp <;> omega); (· intro i h; simp [flatOpenWrites] at h ⊢; omega)))
private theorem flatten_open (fp first dst : ℕ) (hf : 257 < fp) :
    PaidRule (code (seqs flatOpen)) (flatOpenWrites fp) (flatInputs fp first dst)
      (field fp 76 dst::flatState fp first dst) 21 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (seqs [code (SlideWorkspace.move 76 11),code (SlideWorkspace.move 77 11),
    code (SlideWorkspace.move 78 56),readParent 78 234]) _ _ _
  apply beginRule
  apply advance (move_parent fp 76 11 dst hf)
  · unfold flatInputs; slide_read_sources
  · intro i h; simp [flatOpenWrites] at h ⊢; omega
  adv (move_parent fp 77 11 dst hf)
  adv (move_parent fp 78 56 first hf)
  adv (read_parent fp 78 first 234 hf)
  exact finishRule (by unfold flatState flatInputs; slide_read_sources <;> apply (park_scalar ..).mpr <;> simp <;> omega)

/-- Full original flattening from the committed physical chain. The directory
starts at the old cursor and the next free word follows the final descriptor. -/
theorem flatten_uniform (fp floor dst : ℕ) (xs : List Chunk) (hf : 257 < fp)
    (flo : fp+96 ≤ floor) (room : floor ≤ dst) (rooms : ∀ c∈xs, ChunkRoom floor dst c) :
    let endPos := dst+5*(chunkQueries xs).length
    Paid (code ConditionProgram.flatten) (flatWrites fp dst endPos)
      (fun u => SlideMemory.Known (flatInputs fp (firstNode xs) dst) u ∧ Chain floor dst xs u)
      (fun v => SlideMemory.Known [reg 14 fp,field fp 76 dst,field fp 11 endPos] v ∧
        DurableDir floor endPos dst (chunkQueries xs) v)
      (21+(walkFee xs+(6+0))) := by
  intro endPos
  let E := flatWrites fp dst endPos
  let head := flatOpen.map code
  have first : Paid (seqs head) E
      (fun u => SlideMemory.Known (flatInputs fp (firstNode xs) dst) u ∧ Chain floor dst xs u)
      (fun v => SlideMemory.Known (field fp 76 dst::flatState fp (firstNode xs) dst) v ∧ Chain floor dst xs v) 21 := by
    apply SlideInstall.keepPaid (flatten_open fp (firstNode xs) dst hf) (Finset.subset_union_left.trans Finset.subset_union_left)
      (fun u (h : SlideMemory.Known _ u ∧ Chain floor dst xs u) => h.1)
    intro u v h fr out
    exact ⟨out,Chain.keep h.2 rooms (by intro i lo hi; apply fr; simp [flatOpenWrites]; omega)⟩
  have mid := flatten_walk_uniform fp floor dst xs dst hf flo le_rfl rooms
  have loop : Paid (Named.Stmt.whilePos 234 (code ConditionProgram.flattenItem)) E
      (fun v => SlideMemory.Known (field fp 76 dst::flatState fp (firstNode xs) dst) v ∧ Chain floor dst xs v)
      (fun v => SlideMemory.Known (field fp 76 dst::flatState fp 0 endPos) v ∧
        DurableDir floor endPos dst (chunkQueries xs) v) (walkFee xs) := by
    apply SlideInstall.keepPaid mid (Finset.subset_union_right.trans Finset.subset_union_left)
      (fun u (h : SlideMemory.Known (field fp 76 dst::flatState fp (firstNode xs) dst) u ∧ _) => ⟨h.1.2,h.2⟩)
    intro u v h fr out
    have keep := fr (fp+76) (by simp [walkWrites,itemHeadWrites,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)
    exact ⟨⟨(scalar_holds ..).mpr (keep.trans ((scalar_holds ..).mp h.1.1)),out.1⟩,out.2⟩
  have last : Paid (code (SlideWorkspace.move 11 77)) E
      (fun v => SlideMemory.Known (field fp 76 dst::flatState fp 0 endPos) v ∧ DurableDir floor endPos dst (chunkQueries xs) v)
      (fun v => SlideMemory.Known [reg 14 fp,field fp 76 dst,field fp 11 endPos] v ∧
        DurableDir floor endPos dst (chunkQueries xs) v) 6 := by
    apply SlideInstall.keepPaid (SlideStraightCost.paid (move_parent fp 11 77 endPos hf) (show _=some 6 from rfl))
      Finset.subset_union_right (fun u (h : SlideMemory.Known (field fp 76 dst::flatState fp 0 endPos) u ∧
        DurableDir floor endPos dst (chunkQueries xs) u) => ⟨h.1.2.1,h.1.2.2.2.2.1,trivial⟩)
    intro u v h fr out
    refine ⟨⟨(scalar_holds ..).mpr ((fr _ (by simp; omega)).trans ((scalar_holds ..).mp h.1.2.1)),
      (scalar_holds ..).mpr ((fr _ (by simp; omega)).trans ((scalar_holds ..).mp h.1.1)),out⟩,?_⟩
    exact DurableDir.keep h.2 (by intro i lo hi; apply fr; simp; omega)
  exact SlideLink.paid head _ first (loop.seq (last.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
