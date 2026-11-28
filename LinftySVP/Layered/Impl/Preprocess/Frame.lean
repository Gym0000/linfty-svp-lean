import LinftySVP.Layered.Impl.Preprocess.Layout

/-! Separation of the child packet, caller packet, spill words and free gap. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit

structure StagingData (x : Call) (m : Memory) : Prop where
  parent : m 0 = x.w.ptr
  child : m 7 = x.child.ptr
  zero : m 8 = 0
  parentWords : Read m x.w.ptr ((x.request.payload.length : ℤ)::x.request.payload)
  savedPtr : m x.spill = x.child.ptr
  backlink : m (x.child.ptr-1) = x.w.ptr
  childPacket : PacketData x.child (wordsB x.g.basis) (m.update 0 x.child.ptr)

namespace Call
variable (x : Call)

def dataCells := cellRange x.w.ptr (x.request.payload.length+1)
def savedCells := cellRange x.spill 1
def backCells : Finset ℕ := {x.child.ptr-1}
def parkedCells := x.dataCells ∪ (x.savedCells ∪ x.backCells)
def gapCells := Finset.Ico (x.spill+1) (x.child.ptr-1)
def activeCells := footprint x.child ∪ x.parkedCells

private theorem partition_ranges (base len spill child top : ℕ)
    (apart : base+len=spill) (above : 257 < base) (room : spill+2 ≤ child)
    (cap : child ≤ top) :
    let data := cellRange base len
    let saved := cellRange spill 1
    let back : Finset ℕ := {child-1}
    let callee := Finset.range 258 ∪ Finset.Ico child top
    let park := data ∪ (saved ∪ back)
    let gap := Finset.Ico (spill+1) (child-1)
    Disjoint saved back ∧ Disjoint data (saved ∪ back) ∧ Disjoint callee park ∧
      Disjoint (callee ∪ park) gap ∧ (callee ∪ park) ∪ gap = (Finset.range 258 ∪ Finset.Ico base top) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    first | apply Finset.disjoint_left.mpr; intro i h₁ h₂ | ext i
    simp only [cellRange,Finset.mem_Ico,Finset.mem_union,Finset.mem_range,Finset.mem_singleton] at *
    omega

theorem partition (fits : x.Fits) :
    Disjoint x.savedCells x.backCells ∧
    Disjoint x.dataCells (x.savedCells ∪ x.backCells) ∧
    Disjoint (footprint x.child) x.parkedCells ∧ Disjoint x.activeCells x.gapCells ∧
    x.activeCells ∪ x.gapCells = footprint x.w := by
  have lay := x.space fits
  simpa only [dataCells,savedCells,backCells,parkedCells,activeCells,gapCells,footprint,x.child_hi] using
    partition_ranges x.w.ptr (x.request.payload.length+1) x.spill x.child.ptr x.w.hi
      (by unfold spill; omega) x.w.above lay.2.1 (by (have := lay.2.2; omega))

def workPre (r : Reduction) {N} (sm : SmallSolution N) : HProp :=
  staged x.w x.child ((x.childPort r sm).pre () ∗ x.parked)

def workPost (r : Reduction) {N} (sm : SmallSolution N) (A : RationalBasis x.a.n) : HProp :=
  resumed .reduction x.w x.child ((x.childPort r sm).post A ∗ x.parked)

private theorem slice_set_zero {d : Finset ℕ} {m : Memory} (zero : 0 ∈ d) (p : ℤ) :
    Function.update (Heap.slice d m) 0 (some p) = Heap.slice d (m.update 0 p) := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [Heap.slice,zero,Finsupp.update_apply]
  · simp [Heap.slice,h,Finsupp.update_apply]

private theorem gap_rep {m : Memory} (fits : x.Fits) :
    x.spare (Heap.slice x.gapCells m) := by
  have saved := (x.space fits).2.1
  refine ⟨m,?_⟩
  have eq : x.spill+1+(x.child.ptr-1-(x.spill+1))=x.child.ptr-1 := by omega
  simp [gapCells,cellRange,eq]

private theorem parked_rep {m : Memory} (fits : x.Fits) (h : StagingData x m) :
    x.parked (Heap.slice x.parkedCells (m.update 0 x.child.ptr)) := by
  have parts := x.partition fits
  have sp : 257 < x.spill := x.w.above.trans_le (by unfold spill; omega)
  have bk : 257 < x.child.ptr-1 := by have := (x.space fits).2.1; omega
  change (IsArray x.w.ptr ((x.request.payload.length : ℤ)::x.request.payload) ∗
    IsArray x.spill x.saved ∗ ((x.child.ptr-1) ↦ₕ (x.w.ptr : ℤ)))
      (Heap.slice (x.dataCells ∪ (x.savedCells ∪ x.backCells)) (m.update 0 x.child.ptr))
  refine slice_sep parts.2.1 ?_ (slice_sep parts.1 ?_ ?_)
  · apply read_array
    exact h.parentWords.congr (fun i hi => by
      have := x.w.above
      rw [Finsupp.update_apply,ite_eq_right (by omega)])
  · apply read_array
    apply read_cons.mpr
    refine ⟨?_,fun i hi => by simp at hi⟩
    rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact h.savedPtr
  · apply Heap.slice_congr
    intro i hi
    change i ∈ ({x.child.ptr-1} : Finset ℕ) at hi
    rw [Finset.mem_singleton.mp hi,Finsupp.update_apply,ite_eq_right (by omega)]
    exact h.backlink

theorem staged_rep (r : Reduction) {N} (sm : SmallSolution N)
    {m : Memory} (fits : x.Fits) (h : StagingData x m) :
    (x.workPre r sm ∗ x.spare) (Heap.slice (footprint x.w) m) := by
  obtain ⟨_,_,parkedSep,gapSep,whole⟩ := x.partition fits
  rw [← whole]
  refine slice_sep gapSep ?_ (x.gap_rep fits)
  have reg (i : ℕ) (hi : i < 258) : i ∈ x.activeCells :=
    Finset.mem_union_left _ (bank_owned _ hi)
  refine ⟨by rw [Heap.slice,ite_eq_left (reg 7 (by decide)),h.child] <;> rfl,
    by rw [Heap.slice,ite_eq_left (reg 8 (by decide)),h.zero],
    by rw [Heap.slice,ite_eq_left (reg 0 (by decide)),h.parent] <;> rfl,?_⟩
  rw [slice_set_zero (reg 0 (by decide))]
  have childPre : (x.childPort r sm).pre () (Heap.slice (footprint x.child) (m.update 0 x.child.ptr)) :=
    ⟨x.child_sized fits,h.childPacket.packet⟩
  exact slice_sep parkedSep childPre (x.parked_rep fits h)

theorem transport_frame (r : Reduction) {N} (sm : SmallSolution N)
    {m u : Memory} {F : HProp} (fits : x.Fits) (h : StagingData x u)
    (before : holds (x.request.input x.w ∗ F) m)
    (same : SameOutside (footprint x.w) m u) :
    holds (x.workPre r sm ∗ (x.spare ∗ F)) u := by
  rw [← sep_assoc]
  exact replaceSlice before (fun _ hp => packet_domain hp.2) same (x.staged_rep r sm fits h)

private theorem slice_domain (cells : Finset ℕ) (m : ℕ → ℤ) :
    HasDomain (Heap.slice cells m) cells := by
  intro i
  by_cases hi : i ∈ cells <;> simp [Heap.slice,hi]

private theorem sep_domain {P Q : HProp} {a b : Finset ℕ} {h : Heap}
    (hp : ∀ f, P f → HasDomain f a) (hq : ∀ f, Q f → HasDomain f b) (hrep : (P ∗ Q) h) :
    HasDomain h (a ∪ b) := by
  obtain ⟨l,r,hl,hr,_,rfl⟩ := hrep
  intro i
  rw [Finset.mem_union,← hp l hl i,← hq r hr i]
  cases eq : l i <;> simp [eq]

private theorem parked_domain {h : Heap} (hp : x.parked h) : HasDomain h x.parkedCells := by
  apply sep_domain (a := x.dataCells) (b := x.savedCells ∪ x.backCells) _ _ hp
  · rintro l hl
    rw [show l = _ from hl]
    exact slice_domain _ _
  · intro l hl
    apply sep_domain (a := x.savedCells) (b := x.backCells) _ _ hl
    · rintro f hf
      rw [show f = _ from hf]
      exact slice_domain _ _
    · rintro f hf
      rw [show f = _ from hf]
      exact slice_domain _ _

theorem resumed_domain (r : Reduction) {N} (sm : SmallSolution N)
    (A : RationalBasis x.a.n) (fits : x.Fits) {h : Heap}
    (hp : (x.workPost r sm A ∗ x.spare) h) : HasDomain h (footprint x.w) := by
  rw [← (x.partition fits).2.2.2.2]
  apply sep_domain (a := x.activeCells) (b := x.gapCells) _ _ hp
  · intro k hk i
    have hd : HasDomain (Function.update k 0 (some (x.child.ptr : ℤ))) x.activeCells :=
      sep_domain (fun _ hk => packet_domain hk) (fun _ hk => x.parked_domain hk) hk.1.2
    by_cases eq : i = 0
    · subst i
      simp [hk.1.1,show 0 ∈ x.activeCells from Finset.mem_union_left _ (bank_owned _ (by decide))]
    · simpa only [Function.update_of_ne eq] using hd i
  · rintro k ⟨v,rfl⟩
    have eq : x.spill+1+(x.child.ptr-1-(x.spill+1))=x.child.ptr-1 := by
      have := (x.space fits).2.1
      omega
    have hgap : cellRange (x.spill+1) (x.child.ptr-1-(x.spill+1)) = x.gapCells := by
      simp only [gapCells,cellRange,eq]
    rw [← hgap]
    exact slice_domain _ _

structure Readback (A : RationalBasis x.a.n) (m : Memory) : Prop where
  parent : m 0 = x.w.ptr
  flag : 0 < m 3
  words : Read m x.w.ptr ((x.request.payload.length : ℤ)::x.request.payload)
  savedPtr : m x.spill = x.child.ptr
  packet : PacketData x.child (wordsB A) (m.update 0 x.child.ptr)

theorem readback (r : Reduction) {N} (sm : SmallSolution N) {A : RationalBasis x.a.n}
    {m : Memory} (hp : holds (x.workPost r sm A) m) :
    x.Readback A m := by
  obtain ⟨d,h⟩ := hp
  have d0 : 0 ∈ d := by
    by_contra hn
    have h0 := h.1.1
    change Heap.slice d m 0 = some (x.w.ptr : ℤ) at h0
    rw [Heap.slice,ite_eq_right hn] at h0
    cases h0
  have changed : holds ((x.childPort r sm).post A ∗ x.parked) (m.update 0 x.child.ptr) := by
    refine ⟨d,?_⟩
    rw [← slice_set_zero d0]
    exact h.1.2
  have pack : PacketData x.child (wordsB A) (m.update 0 x.child.ptr) := packetData (holds_left changed)
  have parked := holds_right changed
  have par := holds_left (show holds (IsArray x.w.ptr ((x.request.payload.length : ℤ)::x.request.payload) ∗
    IsArray x.spill x.saved ∗ ((x.child.ptr-1) ↦ₕ (x.w.ptr : ℤ))) _ from parked)
  have save := holds_left (holds_right (show holds
    (IsArray x.w.ptr ((x.request.payload.length : ℤ)::x.request.payload) ∗
    IsArray x.spill x.saved ∗ ((x.child.ptr-1) ↦ₕ (x.w.ptr : ℤ))) _ from parked))
  obtain ⟨flag,hf,good⟩ := h.2
  have above := x.w.above
  have sp : x.w.ptr ≤ x.spill := by unfold spill; omega
  refine ⟨holds_read (show holds (x.workPost r sm A) m from ⟨d,h⟩) (fun _ h => h.1.1),?_,?_,?_,pack⟩
  · rw [slice_value hf]
    exact good.mpr (Or.inl rfl)
  · intro i hi
    have eq := holds_read par (fun _ h => array_value h hi)
    rwa [Finsupp.update_apply,ite_eq_right (by omega)] at eq
  · have eq := holds_read save (fun _ h => array_value h (i := 0) (by simp only [saved,List.length_singleton]; decide))
    have atSpill : (m.update 0 x.child.ptr) x.spill = (x.child.ptr : ℤ) := eq
    rwa [Finsupp.update_apply,ite_eq_right (by omega)] at atSpill

end Call
end LinftySVP.Layered.Main.Impl.Preprocess
