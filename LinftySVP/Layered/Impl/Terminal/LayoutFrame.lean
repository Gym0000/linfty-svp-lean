import LinftySVP.Layered.Impl.Terminal.LayoutFields

/-! Exact footprint for the fixed layout block. The four prices already
installed by the scalar bootstrap occupy distinct slots. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit

def setupRegs : Finset ℕ := {9,10}
def changed (s : ℕ) : Finset ℕ := reg 150 ∪ Finset.Icc 166 179 ∪ setupRegs ∪
  (storeWrites s wireFields ∪ storeWrites s areaFields)

theorem wire_legal : ∀ e ∈ wireFields, e.1 < Machine.fixedSlots ∧ e.2.val ≠ 245 := by
  intro e he
  simp only [wireFields,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem area_legal : ∀ e ∈ areaFields, e.1 < Machine.fixedSlots ∧ e.2.val ≠ 245 := by
  intro e he
  simp only [areaFields,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem store_kept {fields s m u} (f : SameOutside (storeWrites s fields) m u) (high : 257 < s)
    (q : ℕ) (low : q ≤ 256) (other : q ≠ 245) : u q=m q := by
  apply f
  simp only [storeWrites,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or]
  exact ⟨other,by rintro ⟨e,_,eqn⟩; omega⟩

theorem changed_kept {m u s} (f : SameOutside (changed s) m u) (high : 257 < s)
    (q : ℕ) (low : q ≤ 256) (other : q ∉ reg 150 ∪ Finset.Icc 166 179 ∪ setupRegs ∪ {245}) : u q=m q := by
  apply f
  simp only [changed,Finset.mem_union,storeWrites,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or] at *
  simp only [Finset.mem_singleton] at other
  constructor
  · exact other.1
  · exact ⟨⟨other.2,by rintro ⟨e,_,eqn⟩; omega⟩,⟨other.2,by rintro ⟨e,_,eqn⟩; omega⟩⟩

theorem before_heap {m u s} (f : SameOutside (changed s) m u) (q : ℕ) (above : 256 < q) (below : q < s) :
    u q=m q := by
  apply f
  simp only [changed,reg,setupRegs,storeWrites,Finset.mem_union,Finset.mem_Icc,Finset.mem_insert,
    Finset.mem_singleton,List.mem_toFinset,List.mem_map,not_or]
  constructor
  · omega
  · exact ⟨⟨by omega,by rintro ⟨e,_,eqn⟩; omega⟩,⟨by omega,by rintro ⟨e,_,eqn⟩; omega⟩⟩

theorem prices_preserved {a s m u} (f : SameOutside (changed s) m u) (high : 257 < s)
    (p : Bootstrap.Prices a s m) : Bootstrap.Prices a s u := by
  have keep := changed_kept f high
  have slots (i : ℕ) (which : i ∈ ([0,3,8,9] : List ℕ)) : u (s+i)=m (s+i) := by
    apply f
    simp [changed,storeWrites,wireFields,areaFields,reg,setupRegs] at *
    omega
  exact ⟨⟨(keep 240 (by decide) (by decide)).trans p.constants.zero,(keep 241 (by decide) (by decide)).trans p.constants.one,
    (keep 242 (by decide) (by decide)).trans p.constants.two,(keep 243 (by decide) (by decide)).trans p.constants.three,
    (keep 244 (by decide) (by decide)).trans p.constants.spill⟩,
    ⟨(slots 0 (by decide)).trans p.fields.child,(slots 3 (by decide)).trans p.fields.balance,
     (slots 8 (by decide)).trans p.fields.fee,(slots 9 (by decide)).trans p.fields.pitch⟩,
    (keep 40 (by decide) (by decide)).trans p.dim,(keep 42 (by decide) (by decide)).trans p.pitch,
    (keep 44 (by decide) (by decide)).trans p.budget,(keep 45 (by decide) (by decide)).trans p.fee⟩

theorem packet_preserved {w : Window} {xs : List ℤ} {m u} (p : PacketData w xs m)
    (f : SameOutside (changed (w.ptr+xs.length+1)) m u) : PacketData w xs u := by
  have above := w.above
  have keep := changed_kept f (by omega)
  exact ⟨(keep 0 (by decide) (by decide)).trans p.base,(keep 1 (by decide) (by decide)).trans p.brkReg,
    (keep 2 (by decide) (by decide)).trans p.top,(before_heap f _ (by decide) (by omega)).trans p.brk,p.room,
    (before_heap f _ (by omega) (by omega)).trans p.head,fun i hi => (before_heap f _ (by omega) (by omega)).trans (p.word i hi)⟩

theorem charge_path {w : Window} {m : Memory} {n fee work : ℕ} (count : m 165=n) (one : m 241=1)
    (f : m 45=fee) (b : m 44=work) (z : m 240=0) (regRoom : 256 < w.hi) (nc : n+1 ≤ w.hi)
    (fc : fee ≤ w.hi) (wc : work ≤ w.hi) :
    let u := evalBlock setupCharge m
    Steps w (block setupCharge) m u 3 ∧ SameOutside setupRegs m u := by
  let tr : List Merge.Words.Instruction := [.add 10 165 241 n 1,.mul 10 10 45 (n+1) fee,.add 9 44 240 work 0]
  have ok : Merge.Words.valid w setupRegs tr m := by
    simp [tr,setupRegs,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.put,Merge.Words.Instruction.value,Finsupp.update_apply, *] <;> omega
  obtain ⟨safe,write,_⟩ := Merge.Words.trace regRoom ok
  exact ⟨Steps.block _ safe,evalBlock_frame write⟩

end LinftySVP.Layered.Main.Impl.Terminal.Layout
