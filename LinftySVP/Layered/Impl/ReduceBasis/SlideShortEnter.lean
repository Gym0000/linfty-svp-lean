import LinftySVP.Layered.Impl.ReduceBasis.SlideShortOpening
import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokeFields

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

def wires {m d k qs} (l : Layout m d k qs) : List Wire :=
  [⟨0,0,m⟩,⟨1,1,d⟩,⟨2,2,l.bp⟩,⟨5,5,k⟩,⟨10,18,l.up⟩,⟨14,14,l.desc⟩,⟨15,15,l.data⟩,⟨16,16,0⟩]
def installPointer (r : R) (n : ℕ) : Text := Layered.block [.const 152 (n : ℤ),.add r 151 152]

theorem pointer (r : R) (cp n : ℕ) :
    Rule (installPointer r n) {152,r.val} [reg 151 cp] [reg r.val (cp+n)] := by
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v hu hv
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,hu,hv]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h ⊢
    exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),by
      simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]⟩

def enterTexts := [SlideWorkspace.get 11 151,SlideCalls.toChild 80 3,SlideCalls.saveInChild,
  seqs ([(0,0),(1,1),(2,2),(5,5),(10,18),(14,14),(15,15),(16,16)].map (fun (x : ℕ × ℕ) => SlideCalls.passField x.1 x.2)),
  installPointer 152 96,SlideCalls.toChild 11 152,installPointer 3 0]

def enterArea {m d k qs} (l : Layout m d k qs) := insert 3 SlideDescriptors.bank ∪ Finset.Ico l.work (l.work+87)
def childInputs {m d k qs} (l : Layout m d k qs) (B : Mat m d) :=
  [reg 3 l.work,field l.work 0 m,field l.work 1 d,field l.work 2 l.bp,field l.work 5 k,
   field l.work 10 l.up,field l.work 11 (l.work+96),field l.work 14 l.desc,field l.work 15 l.data,
   field l.work 16 0,basis l.bp B]
def parked {m d k qs} (l : Layout m d k qs) :=
  [field l.work 80 l.fp]++low.fields l.work 81++[field l.fp 12 0,field l.fp 13 0]++fixedFields l

theorem memWire {m d k qs} (l : Layout m d k qs) (i : ℕ) : i ∈ destinations l.work (wires l) ↔
    i=152 ∨ i=155 ∨ i=l.work ∨ i=l.work+1 ∨ i=l.work+2 ∨ i=l.work+5 ∨ i=l.work+10 ∨
    i=l.work+14 ∨ i=l.work+15 ∨ i=l.work+16 := by
  simp [destinations,wires,or_assoc]

macro "short_enter_bounds" l:ident : tactic => `(tactic|
  (try simp only [enterArea,savedArea,memWire,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,Finset.mem_singleton,Finset.mem_Ico] at *
   short_layout $l))
macro "short_enter_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; short_enter_bounds $l)
    | (apply park_plane; intro _ _ _; short_enter_bounds $l)))
macro "short_enter_step " l:ident t:term : tactic => `(tactic|
  (apply $t; (· short_enter_reads $l); (· intro _ _; short_enter_bounds $l)))

/-- Park the old frame and six controls, marshal the projected slide arguments
and transfer physical register 3 to the allocated child frame. -/
theorem enter {m d k qs} (l : Layout m d k qs) (B : Mat m d) :
    PaidRule (seqs enterTexts) (enterArea l) (openingOut l B) (childInputs l B++parked l) 79 := by
  apply SlideStraightCost.paid (ok := by rfl)
  apply beginRule
  short_enter_step l advance (loadField l.fp 11 l.work 151 l.high)
  short_enter_step l advance (storeChild l.work 80 l.fp 3 (by decide))
  short_enter_step l advance (save l.work low (by short_layout l))
  have marshal := passMany l.fp l.work (wires l) l.high (by short_layout l) (by
    intro y hy; simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by change ([0,1,2,5,10,14,15,16]:List ℕ).Nodup; decide)
  change Rule _ _ ([reg 3 l.fp,reg 151 l.work]++[field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,
    field l.fp 5 k,field l.fp 18 l.up,field l.fp 14 l.desc,field l.fp 15 l.data,field l.fp 16 0])
    [field l.work 0 m,field l.work 1 d,field l.work 2 l.bp,field l.work 5 k,field l.work 10 l.up,
     field l.work 14 l.desc,field l.work 15 l.data,field l.work 16 0] at marshal
  short_enter_step l advance marshal
  short_enter_step l advance (pointer 152 l.work 96)
  short_enter_step l advance (storeChild l.work 11 (l.work+96) 152 (by decide))
  have transfer := pointer 3 l.work 0
  rw [Nat.add_zero] at transfer
  short_enter_step l advance transfer
  exact finishRule (by short_enter_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
