import LinftySVP.Layered.Impl.Terminal.HeavyCountHeads

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Kit Termination
variable {w : Window} {N C st len : ℕ} {a : Stable.Arena w N C st len} {p : Page a}

def scatterLoads : List Load := [(144,22),(155,10),(156,18)]
def scatterHeadRegs : Finset ℕ := {143,144,155,156,245}
def leafHeadRegs : Finset ℕ := {143,152,157,158,245}
def layerHeadRegs : Finset ℕ := {161,162,245}

theorem end_header {m : Memory} (h : Fields p m) (pitch : m 140=C) (base : m 141=p.counts) :
    let u := evalBlock endHeader m
    Steps w (block endHeader) m u 7 ∧ SameOutside endRegs m u ∧
      u 151=(a.offsets : ℤ) ∧ Stable.Ends.Cursor u p.counts a.offsets C 0 := by
  have off := h.slots (17,a.offsets) (by simp [Page.bindings])
  have hi := p.word (17,a.offsets) (by simp [Page.bindings])
  obtain ⟨load,f,read⟩ := DirectoryBank.load 151 h.constants.spill off p.low hi.1 (Merge.Rank.address_word w hi.2)
  let v := evalBlock (Machine.loadSlot 151 17) m
  have upper := p.room; have low := p.low
  have z : v 240=0 := (f 240 (by decide)).trans h.constants.zero
  have ct : v 141=p.counts := (f 141 (by decide)).trans base
  have l : v 140=C := (f 140 (by decide)).trans pitch
  have ptr : v 151=(a.offsets : ℤ) := read
  let ops : Ops := [Machine.mov 142 141,Machine.mov 152 151,Machine.mov 143 140,.const 153 0]
  have wc : addressBits C ≤ _ := (show addressBits C ≤ (w.env 0).width from Merge.Rank.address_word w (by omega))
  have wb : addressBits p.counts ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have wo : addressBits a.offsets ≤ (w.env 0).width := Merge.Rank.address_word w hi.2
  have safe : safeBlock w ops v := by simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    Finsupp.update_apply,memoryAddresses,operands,z,ct,l,ptr,wc,wb,wo,show bits 0=0 by rfl]; omega
  have g := block_frame (D := {142,143,152,153}) ops v (by decide)
  rw [show endHeader=Machine.loadSlot 151 17++ops from rfl,Merge.Signed.eval_append]
  refine ⟨Merge.Sequence.blocks _ _ load (Steps.block _ safe),(f.union_trans g).mono (by decide),(g 151 (by decide)).trans ptr,
    ?_,?_,?_,?_,((f.union_trans g) 241 (by decide)).trans h.constants.one⟩
  all_goals change evalBlock ops v _=_; simp [ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,z,ct,l,ptr]

theorem scatter_header {m : Memory} (h : Fields p m) (end_ : m 145=((st+len : ℕ):ℤ)) :
    let u := evalBlock scatterHeader m
    Steps w (block scatterHeader) m u 11 ∧ SameOutside scatterHeadRegs m u ∧
      u 144=((st+len : ℕ):ℤ) ∧ u 143=(len : ℤ) ∧ u 155=(a.leftSize : ℤ) ∧ u 156=(a.ids : ℤ) := by
  have loc (e) (he : e ∈ scatterLoads) : ∃ v, (e.2,v) ∈ p.bindings := by
    simp only [scatterLoads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl <;> simp [Page.bindings]
  have legal (e) (he : e ∈ scatterLoads) : e.1.val≠244 ∧ e.1.val≠245 := by
    simp only [scatterLoads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl <;> decide
  obtain ⟨load,f,read⟩ := header_loads p scatterLoads h loc legal (by decide)
  let v := evalBlock (Termination.loads scatterLoads) m
  have above := p.low; have room := p.room
  have ptr : v 144=st := read 144 22 _ (by decide) (by simp [Page.bindings])
  have c : v 145=((st+len : ℕ) : ℤ) := (f 145 (by decide)).trans end_
  have z : v 240=0 := (f 240 (by decide)).trans h.constants.zero
  let ops : Ops := [.sub 143 145 144,Machine.mov 144 145]
  have ws : addressBits st ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have we : bits ((st : ℤ)+len) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w (show st+len ≤ w.hi by omega)
  have safe : safeBlock w ops v := by simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    Finsupp.update_apply,memoryAddresses,operands,ptr,z,c,ws,we,show bits 0=0 by rfl]; omega
  have g := block_frame (D := {143,144}) ops v (by decide)
  rw [show scatterHeader=Termination.loads scatterLoads++ops from rfl,Merge.Signed.eval_append]
  refine ⟨Merge.Sequence.blocks _ _ load (Steps.block _ safe),(f.union_trans g).mono (by decide),?_,?_,
    (g 155 (by decide)).trans (read 155 10 _ (by decide) (by simp [Page.bindings])),
    (g 156 (by decide)).trans (read 156 18 _ (by decide) (by simp [Page.bindings]))⟩
  all_goals change evalBlock ops v _=_; simp [ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,c,ptr,z]

theorem leaf_header {m : Memory} (h : Fields p m) (pi : m 140=C) (offsets : m 151=a.offsets) :
    let u := evalBlock leafHeader m
    Steps w (block leafHeader) m u 6 ∧ SameOutside leafHeadRegs m u ∧
      u 157=(p.links : ℤ) ∧ u 158=(p.links : ℤ) ∧ u 152=(a.offsets : ℤ) ∧ u 143=(C : ℤ) := by
  have mem : (19,p.links) ∈ p.bindings := by simp [Page.bindings]
  have bound := p.word _ mem
  obtain ⟨head,f,out⟩ := DirectoryBank.load 157 h.constants.spill (h.slots _ mem) p.low bound.1 (Merge.Rank.address_word w bound.2)
  let v := evalBlock (Machine.loadSlot 157 19) m
  have link : v 157=p.links := out
  have ptr : v 151=a.offsets := (f 151 (by decide)).trans offsets
  have c : v 140=C := (f 140 (by decide)).trans pi
  have zero : v 240=0 := (f 240 (by decide)).trans h.constants.zero
  let ops : Ops := [Machine.mov 158 157,Machine.mov 152 151,Machine.mov 143 140]
  have r := p.room; have lo := p.low
  have wc : addressBits C ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have wp : addressBits a.offsets ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have wl : addressBits p.links ≤ (w.env 0).width := Merge.Rank.address_word w bound.2
  have safe : safeBlock w ops v := by simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    Finsupp.update_apply,memoryAddresses,operands,wc,wp,wl,c,ptr,link,zero,show bits 0=0 by rfl]; omega
  have g := block_frame (D := {143,152,158}) ops v (by decide)
  rw [show leafHeader=Machine.loadSlot 157 19++ops from rfl,Merge.Signed.eval_append]
  refine ⟨Merge.Sequence.blocks _ _ head (Steps.block _ safe),(f.union_trans g).mono (by decide),(g 157 (by decide)).trans link,?_,?_,?_⟩
  all_goals change evalBlock ops v _=_; simp [ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,c,ptr,link,zero]

theorem layer_header {m : Memory} (h : Fields p m) :
    let u := evalBlock layerHeader m
    Steps w (block layerHeader) m u 4 ∧ SameOutside layerHeadRegs m u ∧ u 161=(p.depth : ℤ) ∧ u 162=1 := by
  have mem : (37,p.depth) ∈ p.bindings := by simp [Page.bindings]
  have bound := p.word _ mem
  obtain ⟨head,f,out⟩ := DirectoryBank.load 161 h.constants.spill (h.slots _ mem) p.low bound.1 (Merge.Rank.address_word w bound.2)
  let v := evalBlock (Machine.loadSlot 161 37) m
  let ops : Ops := [.const 162 1]
  have hi := p.low
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w ops v := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,w1]; omega
  have g := block_frame (D := {162}) ops v (by decide)
  rw [show layerHeader=Machine.loadSlot 161 37++ops from rfl,Merge.Signed.eval_append]
  exact ⟨Merge.Sequence.blocks _ _ head (Steps.block _ safe),(f.union_trans g).mono (by decide),(g 161 (by decide)).trans out,
    by simp [ops,evalBlock,Named.Op.lower,bank,Op.eval]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
