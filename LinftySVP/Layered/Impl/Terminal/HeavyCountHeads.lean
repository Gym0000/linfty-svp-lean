import LinftySVP.Layered.Impl.Terminal.HeavyPage

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Kit Termination
variable {w : Window} {N C st len : ℕ} {a : Stable.Arena w N C st len}

def zeroLoads : List Load := [(140,9),(141,16)]
def countLoads : List Load := [(144,22),(145,23),(146,14),(147,15)]
def zeroRegs : Finset ℕ := {140,141,142,143,245}
def countRegs : Finset ℕ := {143,144,145,146,147,245}
def endRegs : Finset ℕ := {142,143,151,152,153,245}

theorem zero_header {p : Page a} {m : Memory} (h : Fields p m) :
    let u := evalBlock zeroHeader m
    Steps w (block zeroHeader) m u 8 ∧ SameOutside zeroRegs m u ∧
      u 140=(C : ℤ) ∧ u 141=(p.counts : ℤ) ∧ u 142=(p.counts : ℤ) ∧ u 143=(C : ℤ) := by
  have loc (e) (he : e ∈ zeroLoads) : ∃ v, (e.2,v) ∈ p.bindings := by
    simp only [zeroLoads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp [Page.bindings]
  have legal (e) (he : e ∈ zeroLoads) : e.1.val≠244 ∧ e.1.val≠245 := by
    simp only [zeroLoads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl <;> decide
  obtain ⟨loads,f,val⟩ := header_loads p zeroLoads h loc legal (by decide)
  let v := evalBlock (Termination.loads zeroLoads) m
  have cap : v 140=C := val 140 9 C (by decide) (by simp [Page.bindings])
  have base : v 141=p.counts := val 141 16 p.counts (by decide) (by simp [Page.bindings])
  have zero : v 240=0 := (f 240 (by decide)).trans h.constants.zero
  have gap := p.room; have off := a.offsetEnd
  have high := p.low
  have cw : addressBits C ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have bw : addressBits p.counts ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  let ops : Ops := [Machine.mov 142 141,Machine.mov 143 140]
  have safe : safeBlock w ops v := by
    simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,operands,
      memoryAddresses,cap,base,zero,cw,bw,show bits 0=0 by rfl]; omega
  have g := block_frame (D := {142,143}) ops v (by decide)
  change Steps w (block (Termination.loads zeroLoads++ops)) m _ 8 ∧ _
  rw [show zeroHeader=Termination.loads zeroLoads++ops from rfl,Merge.Signed.eval_append]
  refine ⟨Merge.Sequence.blocks _ _ loads (Steps.block _ safe),(f.union_trans g).mono (by decide),
    (g 140 (by decide)).trans cap,(g 141 (by decide)).trans base,?_,?_⟩ <;>
    change evalBlock ops v _=_ <;> simp [ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,cap,base]

theorem count_header {p : Page a} {m : Memory} (h : Fields p m) :
    let u := evalBlock countHeader m
    Steps w (block countHeader) m u 13 ∧ SameOutside countRegs m u ∧
      u 144=(st : ℤ) ∧ u 145=((st+len : ℕ) : ℤ) ∧ u 146=(a.records : ℤ) ∧ u 147=(a.masks : ℤ) ∧ u 143=(len : ℤ) := by
  have loc (e) (he : e ∈ countLoads) : ∃ v, (e.2,v) ∈ p.bindings := by
    simp only [countLoads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [Page.bindings]
  have legal (e) (he : e ∈ countLoads) : e.1.val≠244 ∧ e.1.val≠245 := by
    simp only [countLoads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨load,f,val⟩ := header_loads p countLoads h loc legal (by decide)
  let v := evalBlock (Termination.loads countLoads) m
  have start : v 144=st := val 144 22 st (by decide) (by simp [Page.bindings])
  have stop : v 145=((st+len : ℕ) : ℤ) := val 145 23 _ (by decide) (by simp [Page.bindings])
  have recs := val 146 14 a.records (by decide) (by simp [Page.bindings])
  have masks := val 147 15 a.masks (by decide) (by simp [Page.bindings])
  let ops : Ops := [.sub 143 145 144]
  have cap := p.room; have low := p.low
  have sw : addressBits st ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have ew : bits ((st : ℤ)+len) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w (show st+len ≤ w.hi by omega)
  have safe : safeBlock w ops v := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,start,stop,ew,sw]; omega
  have g := block_frame (D := {143}) ops v (by decide)
  change Steps w (block (Termination.loads countLoads++ops)) m _ 13 ∧ _
  rw [show countHeader=Termination.loads countLoads++ops from rfl,Merge.Signed.eval_append]
  exact ⟨Merge.Sequence.blocks _ _ load (Steps.block _ safe),(f.union_trans g).mono (by decide),
    (g 144 (by decide)).trans start,(g 145 (by decide)).trans stop,(g 146 (by decide)).trans recs,(g 147 (by decide)).trans masks,
    by change evalBlock ops v 143=(len : ℤ); simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,start,stop]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
