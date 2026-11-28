import LinftySVP.Layered.Impl.Terminal.HeavyBuilder
import LinftySVP.Layered.Impl.Terminal.SlotPrices
import LinftySVP.Layered.Impl.Terminal.DirectoryArena

/-! The terminal heavy-group builder uses one fixed spill page. Its three
count/index tables and the two immutable input streams are disjoint. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Model Kit Termination

structure Page {w N C start len} (a : Stable.Arena w N C start len) where
  spill : ℕ
  counts : ℕ
  links : ℕ
  depth : ℕ
  pitch : C=2^depth
  low : 257 < spill
  before : spill+44 ≤ a.records
  afterMasks : a.masks+a.leftSize+N ≤ counts
  countEnd : counts+(depth+1)*C ≤ a.offsets
  idSpace : a.ids+N ≤ links
  linkEnd : links+3*((depth+1)*C) ≤ w.hi

variable {w : Window} {N C start len : ℕ} {a : Stable.Arena w N C start len}

def Page.bindings (p : Page a) : List (ℕ × ℕ) :=
  [(9,C),(16,p.counts),(22,start),(23,start+len),(14,a.records),(15,a.masks),
   (17,a.offsets),(10,a.leftSize),(18,a.ids),(19,p.links),(37,p.depth)]

structure Fields (p : Page a) (m : Memory) : Prop where
  constants : Bootstrap.Restored p.spill m
  slots : ∀ e ∈ p.bindings, m (p.spill+e.1)=(e.2 : ℤ)

theorem Page.room (p : Page a) : p.spill+44 ≤ w.hi ∧ p.counts+C ≤ a.offsets ∧
    a.offsets+C ≤ w.hi ∧ a.records+2*(start+len) ≤ w.hi ∧ p.depth ≤ w.hi := by
  have high := p.before; have masks := p.afterMasks; have end_ := p.countEnd
  have ids := p.idSpace; have links := p.linkEnd
  have rr := a.recordEnd; have off := a.offsetEnd
  have cc := Nat.le_mul_of_pos_left C (Nat.succ_pos p.depth)
  change C ≤ (p.depth+1)*C at cc
  have dep : p.depth < C := (Nat.lt_two_pow_self (n := p.depth)).trans_le p.pitch.symm.le
  omega

theorem Page.word (p : Page a) (e : ℕ × ℕ) (mem : e ∈ p.bindings) :
    p.spill+e.1 < w.hi ∧ e.2 ≤ w.hi := by
  have cap := p.room; have lo := p.before; have mask := p.afterMasks
  have off := a.offsetEnd; have ids := p.idSpace; have end_ := p.linkEnd
  simp only [Page.bindings,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem Fields.keep {p : Page a} {m u} (h : Fields p m) (reg : ∀ i ∈ Finset.Icc 240 244, u i=m i)
    (slot : ∀ k < 44, u (p.spill+k)=m (p.spill+k)) : Fields p u := by
  refine ⟨⟨(reg 240 (by decide)).trans h.constants.zero,(reg 241 (by decide)).trans h.constants.one,
    (reg 242 (by decide)).trans h.constants.two,(reg 243 (by decide)).trans h.constants.three,(reg 244 (by decide)).trans h.constants.spill⟩,?_⟩
  intro e he
  apply (slot _ ?_).trans (h.slots e he)
  have idx := List.mem_map_of_mem (f := Prod.fst) he
  simp [Page.bindings] at idx
  omega

theorem header_loads (p : Page a) (xs : List Load) {m : Memory} (h : Fields p m)
    (slots : ∀ e ∈ xs, ∃ v, (e.2,v) ∈ p.bindings) (valid : ∀ e ∈ xs, e.1.val≠244 ∧ e.1.val≠245)
    (unique : (xs.map loadReg).Nodup) :
    let u := evalBlock (loads xs) m
    Steps w (block (loads xs)) m u (3*xs.length) ∧ SameOutside (loadWrites xs) m u ∧
      ∀ r k v, (r,k) ∈ xs → (k,v) ∈ p.bindings → u r.val=(v : ℤ) := by
  have run := loads_path (w := w) xs m h.constants.spill p.low (fun e he => by
    obtain ⟨v,mem⟩ := slots e he
    have bound := p.word (e.2,v) mem
    exact ⟨(valid e he).1,bound.1,h.slots _ mem ▸ Merge.Rank.address_word w bound.2⟩)
  obtain ⟨f,out⟩ := loaded xs m h.constants.spill p.low valid unique
  exact ⟨run,f,fun r k v h₁ h₂ => (out (r,k) h₁).trans (h.slots (k,v) h₂)⟩

theorem rows_keep {xs : List (Fin N)} {a : Stable.Arena w N C start xs.length} {p : Page a}
    {key : Fin N → Fin C} {m u} (h : Stable.InputRows xs a key m)
    (eqn : ∀ i, 257 < i → i < p.counts → u i=m i) : Stable.InputRows xs a key u := by
  have lo := a.recordsHigh; have hi := a.recordEnd; have masks := p.afterMasks
  refine ⟨fun i => (eqn _ ?_ ?_).trans (h.ids i), fun j => (eqn _ ?_ ?_).trans (h.masks j)⟩
  all_goals first | (have b := i.isLt; unfold Stable.recordCell; omega) | (have b := j.isLt; unfold Stable.maskCell; omega)

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
