import LinftySVP.Layered.Impl.Kit

/-! The parent saves its payload, every intervening caller word, and the child backlink.
The saved list in the call protocol describes the actual pre-call contents. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Model Kit

def Owns (d : Finset ℕ) : HProp := fun h => ∃ m : Memory, h = Heap.slice d m

def Keep (lo hi : ℕ) (m : Memory) : HProp := fun h => h = Heap.slice (Finset.Ico lo hi) m

private theorem slice_dom (d : Finset ℕ) (m : ℕ → ℤ) : HasDomain (Heap.slice d m) d := by
  intro i; by_cases h : i ∈ d <;> simp [Heap.slice,h]

private theorem owns_domain {d : Finset ℕ} {h : Heap} (ho : Owns d h) : HasDomain h d := by
  obtain ⟨m,rfl⟩ := ho; exact slice_dom _ _

theorem owns_of_packet {w : Window} {xs : List ℤ} {F : HProp} {m : Memory}
    (h : holds (packet w xs ∗ F) m) : holds (Owns (footprint w) ∗ F) m :=
  replaceSlice h (fun _ => packet_domain) (SameOutside.refl _ _) ⟨m,rfl⟩

theorem owns_step {d : Finset ℕ} {F : HProp} {m u : Memory}
    (h : holds (Owns d ∗ F) m) (same : SameOutside d m u) : holds (Owns d ∗ F) u :=
  replaceSlice h (fun _ => owns_domain) same ⟨u,rfl⟩

theorem packet_of_owns {w : Window} {xs : List ℤ} {F : HProp} {m : Memory}
    (h : holds (Owns (footprint w) ∗ F) m) (data : PacketData w xs m) :
    holds (packet w xs ∗ F) m := replaceSlice h (fun _ => owns_domain) (SameOutside.refl _ _) data.packet

/-- Physical memory immediately before `enter`. -/
structure StagedAt (w c : Window) (parent child : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  ptr : m 7 = c.ptr
  zero : m 8 = 0
  brk : m 257 = (c.ptr+child.length+1 : ℕ)
  head : m c.ptr = child.length
  word : ∀ i (hi : i < child.length), m (c.ptr+1+i) = child[i]
  own : m w.ptr = parent.length
  kept : ∀ i (hi : i < parent.length), m (w.ptr+1+i) = parent[i]
  link : m (c.ptr-1) = w.ptr

/-- Physical memory immediately after `leave`, relative to the memory `m` at
the call. Registers other than 0, 1 and 2 are unconstrained. -/
structure ReturnedAt (w c : Window) (y : List ℤ) (m u : Memory) : Prop where
  base : u 0 = w.ptr
  brkReg : u 1 = 257
  top : u 2 = w.hi
  brk : u 257 = (c.ptr+y.length+1 : ℕ)
  room : c.ptr+y.length+1 ≤ c.hi
  head : u c.ptr = y.length
  word : ∀ i (hi : i < y.length), u (c.ptr+1+i) = y[i]
  same : ∀ i, w.ptr ≤ i → i < c.ptr → u i = m i

private def exactCells (d : Finset ℕ) (m : Memory) : HProp := fun h => h = Heap.slice d m

private theorem exact_sep (d e : Finset ℕ) (m : Memory) (apart : Disjoint d e) :
    exactCells d m ∗ exactCells e m = exactCells (d ∪ e) m := by
  funext h
  apply propext
  constructor
  · rintro ⟨l,r,hl,hr,_,rfl⟩
    change l = _ at hl; change r = _ at hr
    subst l; subst r
    funext i
    by_cases h₁ : i ∈ d <;> by_cases h₂ : i ∈ e <;> simp [Heap.slice,h₁,h₂]
  · rintro rfl; exact slice_sep apart rfl rfl

private theorem exact_array {p : ℕ} {xs : List ℤ} {m : Memory}
    (data : ∀ i (hi : i < xs.length), m (p+i) = xs[i]) :
    IsArray p xs = exactCells (cellRange p xs.length) m := by
  have eqn : Heap.slice (cellRange p xs.length) m =
      Heap.slice (cellRange p xs.length) (fun i => xs[i-p]?.getD 0) := by
    apply Heap.slice_congr
    intro i hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    have hk : k < xs.length := by omega
    simpa [hk] using data k hk
  funext h; simp only [IsArray,exactCells,eqn]

def savedWords (w c : Window) (n : ℕ) (m : Memory) :=
  readArray m (w.ptr+n+1) (c.ptr-1-(w.ptr+n+1))

private theorem parked_eq {a : Input} {i : Id} (p : Request a i) {w c : Window} {m : Memory}
    (lay : w.ptr+p.payload.length+1 < c.ptr)
    (head : m w.ptr = p.payload.length)
    (body : ∀ i (hi : i < p.payload.length), m (w.ptr+1+i) = p.payload[i])
    (link : m (c.ptr-1) = w.ptr) :
    parked p w c (savedWords w c p.payload.length m) = Keep w.ptr c.ptr m := by
  let l := p.payload.length
  let lo := w.ptr+l+1
  let n := c.ptr-1-lo
  have parent : IsArray w.ptr ((p.payload.length : ℤ)::p.payload) =
      exactCells (Finset.Ico w.ptr lo) m := by
    apply exact_array
    rintro (_|j) hj
    · simpa using head
    · change m (w.ptr+(j+1)) = p.payload[j]'(by simpa using hj)
      simpa only [Nat.add_assoc,Nat.add_comm j 1] using body j (by simpa using hj)
  have saved : IsArray lo (savedWords w c l m) = exactCells (cellRange lo n) m := by
    have eqn : (savedWords w c l m).length = n := by simp [savedWords,readArray,lo,n]
    rw [← eqn]
    apply exact_array
    simp [savedWords,readArray,lo]
  have back : ((c.ptr-1) ↦ₕ (w.ptr : ℤ)) = exactCells {c.ptr-1} m := by
    have eqn : Heap.slice {c.ptr-1} m = Heap.slice {c.ptr-1} (fun _ => (w.ptr : ℤ)) :=
      Heap.slice_congr (fun j hj => by obtain rfl := Finset.mem_singleton.mp hj; exact link)
    funext h; simp only [pointsTo,exactCells,eqn]
  change (_ ∗ IsArray lo _ ∗ _) = _
  rw [parent,saved,back,exact_sep,exact_sep]
  · congr 1
    ext j
    simp only [Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton,cellRange,lo,l,n]
    omega
  all_goals
    apply Finset.disjoint_left.mpr
    intro j
    simp only [Finset.mem_union,Finset.mem_singleton,cellRange,Finset.mem_Ico,lo,l,n]
    omega

private theorem window_split {w c : Window} (lo : w.ptr ≤ c.ptr) (hi : c.ptr ≤ c.hi) (top : c.hi = w.hi) :
    Disjoint (footprint c) (Finset.Ico w.ptr c.ptr) ∧
      footprint c ∪ Finset.Ico w.ptr c.ptr = footprint w := by
  have above := w.above
  constructor
  · apply Finset.disjoint_left.mpr; intro i
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  · ext i
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega

private theorem slice_update_zero (w : Window) (m : Memory) (z : ℤ) :
    Function.update (Heap.slice (footprint w) m) 0 (some z) =
      Heap.slice (footprint w) (m.update 0 z) := by
  rw [update_slice (by simp [footprint])]
  congr 1
  funext i
  simp [Finsupp.update_apply,Function.update_apply]

theorem stage_intro {a : Input} {i j : Id} (p : Request a i) (q : Request a j) (w c : Window)
    (F : HProp) (m : Memory) (lay : w.ptr+p.payload.length+1 < c.ptr) (top : c.hi = w.hi)
    (fit : sized c a q.levels q.payload) (own : holds (Owns (footprint w) ∗ F) m)
    (st : StagedAt w c p.payload q.payload m) :
    holds (staged w c (localPre c a q.levels q.payload ∗ parked p w c
      (savedWords w c p.payload.length m)) ∗ F) m := by
  rw [parked_eq p lay st.own st.kept st.link]
  apply replaceSlice own (fun _ => owns_domain) (SameOutside.refl _ _)
  have atReg (i : ℕ) (hi : i < 258) : i ∈ footprint w := Finset.mem_union_left _ (Finset.mem_range.mpr hi)
  refine ⟨by simp [Heap.slice,atReg 7 (by decide),st.ptr],
    by simp [Heap.slice,atReg 8 (by decide),st.zero],
    by simp [Heap.slice,atReg 0 (by decide),st.base],?_⟩
  rw [slice_update_zero]
  have room : c.ptr+q.payload.length+1 ≤ c.hi := (Nat.le_add_right ..).trans fit.1
  have above := c.above
  have packet : PacketData c q.payload (m.update 0 c.ptr) := by
    refine ⟨by simp,by simpa using st.brkReg,by simpa [top] using st.top,
      by simpa using st.brk,room,?_,?_⟩
    · simpa [Finsupp.update_apply,show c.ptr ≠ 0 by omega] using st.head
    · intro i hi
      simpa [Finsupp.update_apply,show c.ptr+1+i ≠ 0 by omega] using st.word i hi
  have cuts := window_split (w := w) (by omega : w.ptr ≤ c.ptr) (by omega : c.ptr ≤ c.hi) top
  rw [← cuts.2]
  apply slice_sep cuts.1 ⟨fit,packet.packet⟩
  apply Heap.slice_congr
  intro i hi
  have lo := (Finset.mem_Ico.mp hi).1
  simp [Finsupp.update_apply,show i ≠ 0 by have := w.above; omega]

private theorem sep_dom {P Q : HProp} {d e : Finset ℕ} {h : Heap} (hp : ∀ a, P a → HasDomain a d)
    (hq : ∀ a, Q a → HasDomain a e) (hs : (P ∗ Q) h) : HasDomain h (d ∪ e) := by
  obtain ⟨l,r,hl,hr,_,rfl⟩ := hs
  intro i
  rw [Finset.mem_union,← hp l hl i,← hq r hr i]
  cases he : l i <;> simp [he]

theorem resume_elim {a : Input} {i : Id} (site : Site) (p : Request a i)
    (w c : Window) (F : HProp) (m u : Memory) (y : List ℤ)
    (lay : w.ptr+p.payload.length+1 < c.ptr) (top : c.hi = w.hi)
    {child : List ℤ} (st : StagedAt w c p.payload child m)
    (h : holds (resumed site w c (packet c y ∗ parked p w c (savedWords w c p.payload.length m)) ∗ F) u) :
    holds (Owns (footprint w) ∗ F) u ∧ ReturnedAt w c y m u := by
  rw [parked_eq p lay st.own st.kept st.link] at h
  have parent := holds_read (holds_left h) (fun _ h => h.1.1)
  have view : holds ((packet c y ∗ Keep w.ptr c.ptr m) ∗ F) (u.update 0 c.ptr) :=
    holds_write h (fun _ h => ⟨⟨_,h.1.1⟩,h.1.2⟩)
  have pair := holds_left view
  have data := packetData (holds_left pair)
  have room := data.room
  have cuts := window_split (w := w) (by omega : w.ptr ≤ c.ptr) (by omega : c.ptr ≤ c.hi) top
  have domain : ∀ h, (packet c y ∗ Keep w.ptr c.ptr m) h → HasDomain h (footprint w) := by
    intro h hh
    rw [← cuts.2]
    apply sep_dom (fun _ => packet_domain) _ hh
    rintro l (eqn : l = Heap.slice _ m)
    rw [eqn]; exact slice_dom _ _
  constructor
  · apply replaceSlice view domain _ ⟨u,rfl⟩
    intro i hi
    have nz : i ≠ 0 := by rintro rfl; exact hi (by simp [footprint])
    simp [Finsupp.update_apply,nz]
  · have above := c.above
    refine ⟨parent,by simpa using data.brkReg,by simpa [top] using data.top,
      by simpa using data.brk,room,?_,?_,?_⟩
    · simpa [Finsupp.update_apply,show c.ptr ≠ 0 by omega] using data.head
    · intro i hi
      simpa [Finsupp.update_apply,show c.ptr+1+i ≠ 0 by omega] using data.word i hi
    · intro i hlo hhi
      have read := holds_read (holds_right pair) (a := i) (v := m i) (fun l hl => by
        rw [show l = _ from hl]; simp [Heap.slice,hlo,hhi])
      simpa [Finsupp.update_apply,show i ≠ 0 by have := w.above; omega] using read

end LinftySVP.Layered.Main.Impl.Compose
