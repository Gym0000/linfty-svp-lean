import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommittedInputV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOpenV7
import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokePrepare

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private field_to_heap_in write_park_in from LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommitV6

def visitSavedFields (q : ℕ) :=
  [field q 81 0,field q 82 0,field q 83 0,field q 84 0,field q 85 0,field q 86 0]

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold initialControls; glue_read_fields); (· intro i h; simp at *; omega)))
private theorem visitSaveInChild (w : Window) (fp q : ℕ) (hi : 257<q) (room : q+96<w.hi) :
    Top.PRule w (code SlideCalls.saveInChild) (insert 155 (Finset.Ico (q+81) (q+87)))
      (reg 151 q::initialControls fp) (visitSavedFields q) 18 := by
  change Top.PRule w (seqs [writePark 81 15,writePark 82 16,writePark 83 17,
    writePark 84 18,writePark 85 19,writePark 86 24]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ (by decide)
  adv₃ (write_park_in w q 81 0 15 (by decide) hi (by omega) (by omega))
  adv₃ (write_park_in w q 82 0 16 (by decide) hi (by omega) (by omega))
  adv₃ (write_park_in w q 83 0 17 (by decide) hi (by omega) (by omega))
  adv₃ (write_park_in w q 84 0 18 (by decide) hi (by omega) (by omega))
  adv₃ (write_park_in w q 85 0 19 (by decide) hi (by omega) (by omega))
  adv₃ (write_park_in w q 86 0 24 (by decide) hi (by omega) (by omega))
  exact Top.finishP (by unfold visitSavedFields; glue_read_fields)

def visitWires (m r bp zp dst dir dataP count : ℕ) : List SlideInvoke.Wire :=
  [⟨0,0,m⟩,⟨1,55,r⟩,⟨2,20,bp⟩,⟨4,21,zp⟩,⟨10,22,dst⟩,⟨14,14,dir⟩,⟨15,15,dataP⟩,⟨16,16,count⟩]

def visitWireInputs (fp m r bp zp dst dir dataP count : ℕ) :=
  [field fp 0 m,field fp 55 r,field fp 20 bp,field fp 21 zp,field fp 22 dst,
   field fp 14 dir,field fp 15 dataP,field fp 16 count]

def visitWireOutputs (q m r bp zp dst dir dataP count : ℕ) :=
  [field q 0 m,field q 1 r,field q 2 bp,field q 4 zp,field q 10 dst,
   field q 14 dir,field q 15 dataP,field q 16 count]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold visitWireInputs; glue_read_fields); (· intro i h; simp at *; omega)))
private theorem visitPassWires (w : Window) (fp q m r bp zp dst dir dataP count : ℕ)
    (hf : 257<fp) (sep : fp+96≤q) (endAt : q+96<w.hi) (mr : m<w.hi) (rh : r<w.hi)
    (bh : bp<w.hi) (zh : zp<w.hi) (dh : dst<w.hi) (ih : dir<w.hi) (wh : dataP<w.hi) (ch : count<w.hi) :
    Top.PRule w (code (seqs ((visitWires m r bp zp dst dir dataP count).map SlideInvoke.Wire.text)))
      ({152,155} ∪ Finset.Ico q (q+17)) (reg 14 fp::reg 151 q::visitWireInputs fp m r bp zp dst dir dataP count)
      (visitWireOutputs q m r bp zp dst dir dataP count) 48 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 6+(6+(6+(6+(6+(6+(6+(6+0)))))))) ?_ (by decide)
  adv (field_to_heap_in w fp q 0 0 m hf (by omega) (by omega) (by omega) mr)
  adv (field_to_heap_in w fp q 1 55 r hf (by omega) (by omega) (by omega) rh)
  adv (field_to_heap_in w fp q 2 20 bp hf (by omega) (by omega) (by omega) bh)
  adv (field_to_heap_in w fp q 4 21 zp hf (by omega) (by omega) (by omega) zh)
  adv (field_to_heap_in w fp q 10 22 dst hf (by omega) (by omega) (by omega) dh)
  adv (field_to_heap_in w fp q 14 14 dir hf (by omega) (by omega) (by omega) ih)
  adv (field_to_heap_in w fp q 15 15 dataP hf (by omega) (by omega) (by omega) wh)
  adv (field_to_heap_in w fp q 16 16 count hf (by omega) (by omega) (by omega) ch)
  exact Top.finishP (by unfold visitWireOutputs; glue_read_fields)

private theorem visitPointerIn (w : Window) (q n : ℕ) (r : R) (hq : 257<q) (room : q+n<w.hi) :
    Top.PRule w (block [.const 152 (n:ℤ),.add r 151 152]) {152,r.val} [reg 151 q] [reg r.val (q+n)] 2 := by
  intro u h
  have ptr := (scalar_holds ..).mp h.1
  change u 151=(q:ℤ) at ptr
  let os : Ops := [.const 152 (n:ℤ),.add r 151 152]
  refine ⟨evalBlock os u,2,Steps.block os ?_,le_rfl,evalBlock_frame ?_,?_⟩
  · simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,ptr]
    window_close
  · simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]
  · simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,reg,scalar_holds,ptr]

def visitInvokePrepareArea (q : ℕ) := ({14,151,152,155} : Finset ℕ) ∪ Finset.Ico q (q+87)
def visitInvokeCaller (fp q m r bp zp dst desc dataP count : ℕ) :=
  initialControls fp ++ field fp 11 q::visitWireInputs fp m r bp zp dst desc dataP count
def visitInvokePrepared (fp q m r bp zp dst desc dataP count : ℕ) :=
  [reg 14 q,field q 11 (q+96),field q 80 fp]++visitSavedFields q++visitWireOutputs q m r bp zp dst desc dataP count

local macro "invoke_reads" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitInvokeCaller,visitInvokePrepared,visitSavedFields,visitWireInputs,
    visitWireOutputs,initialControls,List.cons_append,List.nil_append]
   slide_read_sources
   all_goals apply (park_scalar ..).mpr <;> simp <;> omega))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· invoke_reads); (· intro i h; simp [visitInvokePrepareArea] at *; omega)))
theorem visitInvokePrepare (w : Window) (fp q m r bp zp dst dir dataP count : ℕ)
    (hf : 257<fp) (sep : fp+96≤q) (room : q+96<w.hi) (mr : m<w.hi) (rh : r<w.hi) (bh : bp<w.hi)
    (zh : zp<w.hi) (dh : dst<w.hi) (ih : dir<w.hi) (wh : dataP<w.hi) (ch : count<w.hi) :
    let wires := visitWires m r bp zp dst dir dataP count
    Top.PRule w (code (seqs (SlideInvoke.transferTexts wires))) (visitInvokePrepareArea q)
      (visitInvokeCaller fp q m r bp zp dst dir dataP count) (visitInvokePrepared fp q m r bp zp dst dir dataP count) 79 := by
  intro wires
  change Top.PRule w (seqs [readParent 11 151,writePark 80 14,code SlideCalls.saveInChild,
    code (seqs (wires.map SlideInvoke.Wire.text)),block [.const 152 96,.add 152 151 152],writePark 11 152,
    block [.const 152 0,.add 14 151 152]]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(18+(48+(2+(3+(2+0))))))) ?_ (by decide)
  adv₂ (read_parent_in w fp 11 q 151 hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ (write_park_in w q 80 fp 14 (by decide) (by omega) (by omega) (by omega))
  adv₂ (visitSaveInChild w fp q (by omega) room)
  adv₂ (visitPassWires w fp q m r bp zp dst dir dataP count hf sep room mr rh bh zh dh ih wh ch)
  adv₂ (visitPointerIn w q 96 152 (by omega) room)
  adv₂ (write_park_in w q 11 (q+96) 152 (by decide) (by omega) (by omega) room)
  have switch := visitPointerIn w q 0 14 (by omega) (by omega)
  rw [Nat.add_zero] at switch
  adv₂ switch
  exact Top.finishP (by invoke_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
