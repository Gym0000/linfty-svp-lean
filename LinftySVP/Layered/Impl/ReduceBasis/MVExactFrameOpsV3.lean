import LinftySVP.Layered.Impl.ReduceBasis.MVExactHeadersV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private SlideMemory.twiceRegs from LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryOps

def writeParent (i : ℕ) (r : R) : Text := block [.const 155 i,.add 155 14 155,.store 155 r]
def parentWrites (fp : ℕ) := Face.bankArea ∪ Finset.Ico fp (fp+96)
def enterWrites (fp : ℕ) : Finset ℕ :=
  {15,16,17,18,19,24,152,155,fp+12,fp+13,fp+17,fp+40,fp+41}

theorem write_parent (fp i z : ℕ) (r : R) (nr : r.val≠155) :
    Rule (writeParent i r) {155,fp+i} [reg 14 fp,reg r.val z] [field fp i z] :=
  write_register_offset fp i 14 r z (by decide) nr

theorem set_parent (fp i z : ℕ) :
    Rule (code (SlideWorkspace.set i z)) {152,155,fp+i} [reg 14 fp] [field fp i z] := by
  have loc : ((fp : ℤ)+i).toNat=fp+i := by omega
  have run : Fragment (block [.const 152 z,.const 155 i,.add 155 14 155,.store 155 152])
      {152,155,fp+i} (fun u => u 14=(fp : ℤ)) (fun v => v (fp+i)=(z : ℤ)) := by
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro u v a b
      simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,a,b,loc]
    · intro u h
      exact ⟨evalBlock_frame (by
        simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h,loc]),
        by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h,loc]⟩
  exact run.weaken (fun u h => by simpa [SlideMemory.Known,reg] using h)
    (fun v h => by simpa [SlideMemory.Known,field] using h)

local macro "frame_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· frame_reads); (· intro q h; simp at h ⊢; omega)))
theorem move_parent (fp dst src z : ℕ) (hp : 257<fp) :
    Rule (code (SlideWorkspace.move dst src)) {152,155,fp+dst}
      [reg 14 fp,field fp src z] [field fp dst z] := by
  change Rule (.seq (readParent src 152) (writeParent dst 152)) _ _ _
  apply beginRule
  adv (read_parent fp src z 152 hp)
  have last := write_parent fp dst z 152 (by decide)
  exact SlideCount.retain (last.weaken (fun u h => Journal.read h (by frame_reads)) (fun _ => id))
    (by intro q h; simp at h ⊢; omega) (fun _ _ _ _ out => out)

theorem add_parent (fp dst a b x y : ℕ) (hp : 257<fp) :
    Rule (code (SlideWorkspace.addSlot dst a b)) {152,153,155,fp+dst}
      [reg 14 fp,field fp a x,field fp b y] [field fp dst (x+y)] := by
  change Rule (seqs [readParent a 152,readParent b 153,op (.add 152 152 153),writeParent dst 152]) _ _ _
  apply beginRule
  adv (read_parent fp a x 152 hp)
  adv (read_parent fp b y 153 hp)
  adv (addReg 152 152 153 x y)
  adv (write_parent fp dst (x+y) 152 (by decide))
  exact finishRule (by frame_reads)

theorem two_parent (fp dst a b x y : ℕ) (hp : 257<fp) :
    Rule (code (SlideWorkspace.twoWords dst a b)) {152,153,155,fp+dst}
      [reg 14 fp,field fp a x,field fp b y] [field fp dst (2*(x*y))] := by
  change Rule (seqs [readParent a 152,readParent b 153,
    block [.mul 152 152 153,.add 152 152 152],writeParent dst 152]) _ _ _
  apply beginRule
  adv (read_parent fp a x 152 hp)
  adv (read_parent fp b y 153 hp)
  adv (SlideMemory.twiceRegs x y)
  adv (write_parent fp dst (2*(x*y)) 152 (by decide))
  exact finishRule (by frame_reads)

theorem matrix_parent (fp dst a b x y cur : ℕ) (hp : 257<fp)
    (ha : a≠50) (hb : b≠50) (hd : dst≠11) (hs : dst≠50) :
    Rule (code (SlideCalls.matrix dst a b))
      ({152,153,155,fp+50,fp+dst,fp+11} : Finset ℕ)
      [reg 14 fp,field fp a x,field fp b y,field fp 11 cur]
      [field fp dst cur,field fp 11 (cur+2*(x*y))] := by
  change Rule (.seq (code (SlideWorkspace.twoWords 50 a b))
    (.seq (code (SlideWorkspace.move dst 11)) (code (SlideWorkspace.addSlot 11 11 50)))) _ _ _
  apply beginRule
  adv (two_parent fp 50 a b x y hp)
  adv (move_parent fp dst 11 cur hp)
  have last := add_parent fp 11 11 50 cur (2*(x*y)) hp
  exact SlideCount.retain (last.weaken (fun u h => Journal.read h (by frame_reads)) (fun _ => id))
    (by intro q h; simp at h ⊢; omega) (fun u v h fr out => by
      have keep : (field fp dst cur).Holds u := h _ (by
        apply SlideMemory.latest; simp)
      have atDest := transport (xs := [field fp dst cur]) (by
        simp only [safe_cons,safe_nil,and_true]; apply (park_scalar ..).mpr; simp; omega) fr ⟨keep,trivial⟩
      exact ⟨atDest.1,out⟩)

private theorem clear_controls :
    Rule (block [.const 15 0,.const 16 0,.const 17 0,.const 18 0,.const 19 0,.const 24 0])
      {15,16,17,18,19,24} [] [reg 15 0,reg 16 0,reg 17 0,reg 18 0,reg 19 0,reg 24 0] := by
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intros; rfl
  · intro u _
    refine ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [SlideMemory.Known,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

def initialControls (fp : ℕ) := [reg 14 fp,reg 15 0,reg 16 0,reg 17 0,reg 18 0,reg 19 0,reg 24 0]
def initialLedger (fp : ℕ) := [field fp 12 0,field fp 13 0,field fp 17 0,field fp 40 0,field fp 41 1]

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advance $t; (· frame_reads); (· intro q h; simp [enterWrites] at h ⊢; omega)))
/-- The installed physical entry initializes all controls before a first park. -/
theorem enter_uniform (fp : ℕ) (hp : 257<fp) :
    Paid (code SlideCalls.enterNested) (enterWrites fp) (Known [reg 14 fp])
      (Known (initialControls fp++initialLedger fp)) 26 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (.seq (block [.const 15 0,.const 16 0,.const 17 0,.const 18 0,.const 19 0,.const 24 0])
    (seqs [code (SlideWorkspace.set 12 0),code (SlideWorkspace.set 13 0),code (SlideWorkspace.set 17 0),
      code (SlideWorkspace.set 40 0),code (SlideWorkspace.set 41 1)])) _ _ _
  apply beginRule
  adv₂ clear_controls
  adv₂ (set_parent fp 12 0)
  adv₂ (set_parent fp 13 0)
  adv₂ (set_parent fp 17 0)
  adv₂ (set_parent fp 40 0)
  adv₂ (set_parent fp 41 1)
  exact finishRule (by unfold initialControls initialLedger; frame_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
