import LinftySVP.Layered.Impl.Terminal.ScratchLayout

/-! The two fixed sets of caller-owned spill slots. The table explicitly
relates each concrete register to the immutable input or the disjoint arenas. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit
set_option maxRecDepth 9000

structure Binding where
  field : Field
  value : ℤ

def wireBindings (w : Window) (n p l r : ℕ) : List Binding :=
  [⟨(37,40),n⟩,⟨(38,152),mat n⟩,⟨(2,151),stride n⟩,⟨(33,154),p⟩,⟨(32,155),digits w n⟩,
   ⟨(34,156),ell w n⟩,⟨(35,158),center w n⟩,⟨(10,160),l⟩,⟨(11,163),r⟩,
   ⟨(12,161),((Packet.leftPtr w n+1 : ℕ) : ℤ)⟩,⟨(13,164),((Packet.rightPtr w n l+1 : ℕ) : ℤ)⟩,
   ⟨(30,165),((l+r : ℕ) : ℤ)⟩]

def areaBindings (a : Areas) : List Binding :=
  [⟨(7,166),a.template⟩,⟨(1,167),a.incumbent⟩,⟨(14,169),a.records⟩,⟨(31,171),a.sortTemp⟩,
   ⟨(15,172),a.masks⟩,⟨(16,173),a.counts⟩,⟨(17,175),a.offsets⟩,⟨(18,176),a.ids⟩,⟨(19,177),a.links⟩,
   ⟨(36,178),a.matrices⟩,⟨(39,179),a.cofactors⟩,⟨(4,240),0⟩,⟨(20,240),0⟩]

def wireFields : List Field := [(37,40),(38,152),(2,151),(33,154),(32,155),(34,156),(35,158),(10,160),
  (11,163),(12,161),(13,164),(30,165)]
def areaFields : List Field := [(7,166),(1,167),(14,169),(31,171),(15,172),(16,173),(17,175),(18,176),
  (19,177),(36,178),(39,179),(4,240),(20,240)]
def Binds (binds : List Binding) (m : Memory) : Prop := ∀ e ∈ binds, m e.field.2.val=e.value
def Parked (s : ℕ) (binds : List Binding) (m : Memory) : Prop := ∀ e ∈ binds, m (s+e.field.1)=e.value

theorem wire_values {w n p l r m} (wire : Wire w n p l r m) (dim : m 40=n) :
    Binds (wireBindings w n p l r) m := by
  obtain ⟨_,str,basis,mod,dig,scale,ctr,lc,lb,rc,rb,tot⟩ := wire
  intro e he
  simp only [wireBindings,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem area_values {a m} (work : Work a m) (zero : m 240=0) : Binds (areaBindings a) m := by
  obtain ⟨t,b,r,c,k,h,o,i,l,M,co⟩ := work
  intro e he
  simp only [areaBindings,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem wire_width {w : Window} {n p l r : ℕ}
    (modulus : bits (p : ℤ) ≤ (w.env 0).width) (tot : l+r ≤ w.hi)
    (endAddr : Packet.rightPtr w n l+1 ≤ w.hi) : ∀ e ∈ wireBindings w n p l r, bits e.value ≤ (w.env 0).width := by
  have lx := left_addr w n
  unfold center at lx
  have ea : ell w n=digits w n+n+mat n := rfl
  have di : digits w n=prime w n+1 := rfl
  have rg : Packet.rightPtr w n l=Packet.leftPtr w n+(1+2*n*l) := rfl
  have leftEnd := Merge.Rank.address_word w (show Packet.leftPtr w n+1 ≤ w.hi by omega)
  intro e he
  simp only [wireBindings,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact modulus | exact Merge.Rank.address_word w endAddr | exact leftEnd | apply Merge.Rank.address_word w
  all_goals try unfold center
  all_goals omega

theorem area_width {w : Window} {s n l r : ℕ} (fit : s+Machine.used n l r ≤ w.hi) :
    ∀ e ∈ areaBindings (areas s n l r), bits e.value ≤ (w.env 0).width := by
  let a := areas s n l r
  have last : a.cofactors ≤ w.hi :=
    (Nat.le_add_right _ n).trans ((areas_end s n l r).symm ▸ fit)
  have h₁ : a.template ≤ a.incumbent := (Nat.le_add_right _ 1).trans (Nat.le_add_right _ (mat n))
  have h₂ : a.incumbent ≤ a.records := Nat.le_add_right _ (stride n*2)
  have h₃ : a.records ≤ a.sortTemp := Nat.le_add_right _ (2*(l+r))
  have h₄ : a.sortTemp ≤ a.masks := Nat.le_add_right _ (2*(l+r))
  have h₅ : a.masks ≤ a.counts := Nat.le_add_right _ (l+r)
  have h₆ : a.counts ≤ a.offsets := Nat.le_add_right _ ((n+1)*2^n)
  have h₇ : a.offsets ≤ a.ids := Nat.le_add_right _ (2^n)
  have h₈ : a.ids ≤ a.links := Nat.le_add_right _ r
  have h₉ : a.links ≤ a.matrices := Nat.le_add_right _ ((n+1)*2^n*3)
  have h₁₀ : a.matrices ≤ a.cofactors := Nat.le_add_right _ (n*n*3)
  intro e he
  change e ∈ areaBindings a at he
  simp only [areaBindings,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Nat.zero_le _ | apply Merge.Rank.address_word w; omega

theorem park {w : Window} {s : ℕ} (binds : List Binding) (fields : List Field) {m : Memory}
    (fields_eq : binds.map Binding.field=fields) (source : Binds binds m)
    (width : ∀ e ∈ binds, bits e.value ≤ (w.env 0).width)
    (legal : ∀ e ∈ fields, e.1 < Machine.fixedSlots ∧ e.2.val ≠ 245)
    (unique : (fields.map Prod.fst).Nodup) (ptr : m 244=s) (high : 257 < s) (room : s+Machine.fixedSlots ≤ w.hi) :
    let u := evalBlock (storeList fields) m
    Steps w (block (storeList fields)) m u (3*fields.length) ∧ SameOutside (storeWrites s fields) m u ∧ Parked s binds u := by
  have src : Sources w fields m := ⟨fun e he => by
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp (fields_eq.symm ▸ he)
    have limits := legal b.field he
    exact ⟨limits.1,limits.2,source b mem ▸ width b mem⟩⟩
  obtain ⟨run,frame,all⟩ := stores_path fields src unique ptr high room
  exact ⟨run,frame,fun e he => (all e.field (fields_eq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)).trans (source e he)⟩

def setupCharge : Ops := [.add 10 165 Machine.one,.mul 10 10 45,Machine.mov 9 44]
theorem layout_text : Machine.layout =
    block (wireOps ++ storeList wireFields ++ areaOps ++ storeList areaFields ++ setupCharge) := rfl

end LinftySVP.Layered.Main.Impl.Terminal.Layout
