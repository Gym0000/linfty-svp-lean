import LinftySVP.Algorithm.StructuredLayout

/-!
# Finite footprints in sparse RAM memory
A partial heap distinguishes an owned zero from an absent cell. A machine memory
satisfies an assertion on a finite restriction. Registers include the real control cell.
-/

namespace LinftySVP.Layered
open Algorithm Structured.Named

abbrev Heap := ℕ → Option ℤ
abbrev HProp := Heap → Prop

def Heap.slice (d : Finset ℕ) (v : ℕ → ℤ) : Heap :=
  fun a => if a ∈ d then some (v a) else none

def holds (P : HProp) (m : Memory) : Prop := ∃ d, P (Heap.slice d m)
def emp : HProp := fun h => h = fun _ => none
def hpure (φ : Prop) : HProp := fun h => φ ∧ emp h
def pointsTo (a : ℕ) (v : ℤ) : HProp := fun h => h = Heap.slice {a} (fun _ => v)
def hexists {α : Type*} (P : α → HProp) : HProp := fun h => ∃ x, P x h
def entails (P Q : HProp) : Prop := ∀ h, P h → Q h
def sep (P Q : HProp) : HProp := fun h => ∃ l r, P l ∧ Q r ∧
  (∀ a, l a = none ∨ r a = none) ∧ h = fun a => (l a).or (r a)

scoped infixr:60 " ∗ " => sep
scoped infix:70 " ↦ₕ " => pointsTo
scoped infix:40 " ⊢ₕ " => entails
scoped notation "⌜" p "⌝" => hpure p

theorem sep_assoc (P Q R : HProp) : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) := by
  have option_or_none : ∀ a b : Option ℤ, a.or b = none → a = none ∧ b = none := by
    intro a b h
    cases a <;> cases b <;> simp_all
  have option_or_assoc : ∀ a b c : Option ℤ, (a.or b).or c = a.or (b.or c) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  funext h
  apply propext
  constructor
  · rintro ⟨l, r, hl, hr, hd, he⟩
    obtain ⟨l₁, r₁, hl₁, hr₁, hd₁, he₁⟩ := hl
    subst l
    refine ⟨l₁, fun a => (r₁ a).or (r a), hl₁, ?_, ?_, ?_⟩
    · refine ⟨r₁, r, hr₁, hr, ?_, rfl⟩
      intro a
      rcases hd a with h | h
      · obtain ⟨_, h2⟩ := option_or_none _ _ h
        exact Or.inl h2
      · exact Or.inr h
    · intro a
      rcases hd a with h | h
      · obtain ⟨h1, _⟩ := option_or_none _ _ h
        exact Or.inl h1
      · rcases hd₁ a with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simpa [h2] using h)
    · rw [he]
      funext a
      exact option_or_assoc _ _ _
  · rintro ⟨l, r, hl, hr, hd, he⟩
    obtain ⟨r₁, r₂, hr₁, hr₂, hd₂, he₂⟩ := hr
    subst r
    refine ⟨fun a => (l a).or (r₁ a), r₂, ?_, hr₂, ?_, ?_⟩
    · refine ⟨l, r₁, hl, hr₁, ?_, rfl⟩
      intro a
      rcases hd a with h | h
      · exact Or.inl h
      · obtain ⟨h2, _⟩ := option_or_none _ _ h
        exact Or.inr h2
    · intro a
      rcases hd₂ a with h | h
      · by_cases h2 : r₂ a = none
        · exact Or.inr h2
        · rcases hd a with h1 | h1
          · exact Or.inl (by simp [h1, h])
          · exfalso
            obtain ⟨_, h3⟩ := option_or_none _ _ h1
            exact h2 h3
      · exact Or.inr h
    · rw [he]
      funext a
      exact (option_or_assoc _ _ _).symm
theorem sep_comm (P Q : HProp) : P ∗ Q = Q ∗ P := by
  suffices h : ∀ A B : HProp, A ∗ B ⊢ₕ B ∗ A by
    funext u; exact propext ⟨h P Q u, h Q P u⟩
  rintro A B _ ⟨l, r, hl, hr, hd, rfl⟩
  refine ⟨r, l, hr, hl, fun a => (hd a).symm, funext fun a => ?_⟩
  rcases hd a with e | e <;> simp [e]
@[simp] theorem emp_sep (P : HProp) : emp ∗ P = P := by
  funext h; apply propext; constructor
  · rintro ⟨l, r, hl, hr, _, e⟩
    cases (show l = fun _ => none from hl); simpa using e ▸ hr
  · intro hp; exact ⟨fun _ => none, h, rfl, hp, fun _ => Or.inl rfl, rfl⟩
@[simp] theorem sep_emp (P : HProp) : P ∗ emp = P := (sep_comm _ _).trans (emp_sep _)
theorem sep_mono {P P' Q Q' : HProp} (hp : P ⊢ₕ P') (hq : Q ⊢ₕ Q') :
    P ∗ Q ⊢ₕ P' ∗ Q' := by
  rintro h ⟨l,r,hl,hr,hd,hu⟩; exact ⟨l,r,hp _ hl,hq _ hr,hd,hu⟩
theorem holds_mono {P Q : HProp} (e : P ⊢ₕ Q) {m : Memory} :
    holds P m → holds Q m := fun ⟨d, h⟩ => ⟨d, e _ h⟩
theorem holds_left {P F : HProp} {m : Memory} : holds (P ∗ F) m → holds P m := by
  classical
  rintro ⟨d, l, r, hl, _, _, he⟩
  refine ⟨d.filter (fun a => (l a).isSome), ?_⟩
  suffices e : Heap.slice (d.filter (fun a => (l a).isSome)) m = l by rwa [e]
  funext a
  have atA := congrFun he a
  by_cases ha : a ∈ d <;> cases hv : l a <;>
    simp_all [Heap.slice, Option.or]

def guarded (P : HProp) (r : ℕ) (b : Bool) : HProp := fun h =>
  P h ∧ ∃ v, h r = some v ∧ decide (0 < v) = b

def AllowsTransfer (P : HProp) (ctl : ℕ) : Prop :=
  ∀ h, P h → (∃ v, h ctl = some v) ∧ P (Function.update h ctl (some 1))

private theorem slice_read {d : Finset ℕ} {m : Memory} {a : ℕ} {v : ℤ}
    (h : Heap.slice d m a = some v) : m a = v := by
  by_cases ha : a ∈ d <;> simp_all [Heap.slice]

theorem guard_of_holds {P : HProp} {r : ℕ} {b : Bool} {m : Memory}
    (test : ∀ h, P h → ∃ v, h r = some v ∧ decide (0 < v) = b)
    (hp : holds P m) : decide (0 < m r) = b := by
  obtain ⟨d, hd⟩ := hp
  obtain ⟨v,hv,hb⟩ := test _ hd
  rwa [slice_read hv]

theorem holds_guarded {P F : HProp} {r : ℕ} {m : Memory}
    (owns : ∀ h, P h → ∃ v, h r = some v) (hp : holds (P ∗ F) m) :
    holds (guarded P r (decide (0 < m r)) ∗ F) m := by
  obtain ⟨d,l,f,hl,hf,hd,he⟩ := hp
  obtain ⟨v,hv⟩ := owns _ hl
  exact ⟨d,l,f,⟨hl,v,hv,by rw [slice_read (by simpa [hv] using congrFun he r)]⟩,hf,hd,he⟩

theorem holds_transfer {P F : HProp} {ctl : ℕ} {m : Memory}
    (ok : AllowsTransfer P ctl) (hp : holds (P ∗ F) m) :
    holds (P ∗ F) (m.update ctl 1) := by
  obtain ⟨d,l,f,hl,hf,hd,he⟩ := hp
  obtain ⟨⟨v,hv⟩,write⟩ := ok l hl
  have mem : ctl ∈ d := by
    by_contra h
    simpa [Heap.slice,h,hv] using congrFun he ctl
  refine ⟨d,Function.update l ctl (some 1),f,write,hf,?_,?_⟩
  · intro a
    by_cases ha : a = ctl
    · subst a
      exact Or.inr ((hd ctl).resolve_left (by simp [hv]))
    · simpa [Function.update_of_ne ha] using hd a
  · funext a
    by_cases ha : a = ctl
    · subst a; simp [Heap.slice,mem]
    · simpa [Heap.slice,Function.update_of_ne ha,Finsupp.update_apply,ha] using congrFun he a

def cellRange (p k : ℕ) := Finset.Ico p (p + k)
def IsArray (p : ℕ) (xs : List ℤ) : HProp :=
  fun h => h = Heap.slice (cellRange p xs.length) (fun i => xs[i - p]?.getD 0)
def Junk (p k : ℕ) : HProp := fun h => ∃ v, h = Heap.slice (cellRange p k) v

private theorem mem_sdiff_of_ne {A : ℕ} {cells : Finset ℕ} {x : ℕ} (hx : x ≠ A) :
    x ∈ cells ↔ x ∈ cells \ {A} := by
  rw [Finset.mem_sdiff]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    intro hc
    exact hx (Finset.mem_singleton.mp hc)
  · rintro ⟨h, _⟩
    exact h

private theorem mem_insert_sdiff {A lim : ℕ} {cells : Finset ℕ} {x : ℕ} (hx : x ≠ A) :
    x ∈ insert lim (cells \ {A}) ↔ x ∈ insert lim cells := by
  simp only [Finset.mem_insert]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ((mem_sdiff_of_ne hx).mpr h)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ((mem_sdiff_of_ne hx).mp h)

private theorem addr_mem_insert {V : Type} (a : Allocation V) (base : ℕ) (r : V) :
    a.address base r ∈ insert (a.limit base) (a.cells base) := by
  simp only [Finset.mem_insert]
  exact Or.inr (a.address_mem base r)

private theorem addr_not_mem_insert_sdiff {V : Type} (a : Allocation V) (base : ℕ) (r : V) :
    a.address base r ∉ insert (a.limit base) (a.cells base \ {a.address base r}) := by
  rw [Finset.mem_insert]
  rintro (h | h)
  · exact (a.address_ne_limit base r) h
  · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr rfl)

private theorem disjoint_addr_sdiff {V : Type} (a : Allocation V) (base : ℕ) (r : V) :
    Disjoint ({a.address base r} : Finset ℕ)
      (insert (a.limit base) (a.cells base \ {a.address base r})) := by
  apply Finset.disjoint_left.mpr
  intro x hx1 hx2
  rcases Finset.mem_singleton.mp hx1 with rfl
  exact addr_not_mem_insert_sdiff a base r hx2

private theorem slice_or_merge {d₁ d₂ : Finset ℕ} {v₁ v₂ : ℕ → ℤ} (x : ℕ)
    (hd : Disjoint d₁ d₂) :
    (Heap.slice d₁ v₁ x).or (Heap.slice d₂ v₂ x) =
      if x ∈ d₁ then some (v₁ x) else if x ∈ d₂ then some (v₂ x) else none := by
  by_cases h1 : x ∈ d₁
  · have h2 : x ∉ d₂ := fun h => (Finset.disjoint_left.mp hd) h1 h
    simp [Heap.slice, h1, h2]
  · by_cases h2 : x ∈ d₂
    · simp [Heap.slice, h1, h2]
    · simp [Heap.slice, h1, h2]

/-- The holes are direct registers already owned by a separate assertion such as Pool.
The shared compiler control cell is always included and its contents are unrestricted. -/
def RegsExcept {V : Type} (a : Allocation V) (base : ℕ) (holes : Finset ℕ)
    (v : V → ℤ) : HProp := fun h =>
  (∃ w, h = Heap.slice (insert (a.limit base) (a.cells base \ holes)) w) ∧
  ∀ r, a.address base r ∉ holes → h (a.address base r) = some (v r)

def Regs {V : Type} (a : Allocation V) (base : ℕ) (v : V → ℤ) : HProp :=
  RegsExcept a base ∅ v

theorem regs_split {V : Type} (a : Allocation V) (base : ℕ) (v : V → ℤ) (r : V) :
    Regs a base v = (a.address base r ↦ₕ v r) ∗ RegsExcept a base {a.address base r} v := by
  funext h
  apply propext
  constructor
  · intro hh
    simp only [Regs, RegsExcept, Finset.sdiff_empty] at hh
    rcases hh with ⟨⟨w, hw⟩, hvals⟩
    have hwv : ∀ r' : V, w (a.address base r') = v r' := by
      intro r'
      have hmem : a.address base r' ∈ insert (a.limit base) (a.cells base) :=
        addr_mem_insert a base r'
      have hval := hvals r' (by simp)
      rw [hw] at hval
      simpa [Heap.slice, hmem] using hval
    refine ⟨Heap.slice {a.address base r} (fun _ => v r),
      Heap.slice (insert (a.limit base) (a.cells base \ {a.address base r})) w,
      rfl, ?_, ?_, ?_⟩
    · refine ⟨⟨w, rfl⟩, ?_⟩
      intro r' hne
      have hne' : a.address base r' ≠ a.address base r := by
        intro hcon
        exact hne (Finset.mem_singleton.mpr hcon)
      have hmem : a.address base r' ∈
          insert (a.limit base) (a.cells base \ {a.address base r}) := by
        rw [Finset.mem_insert]
        refine Or.inr (Finset.mem_sdiff.mpr ⟨a.address_mem base r', ?_⟩)
        intro hc
        exact hne' (Finset.mem_singleton.mp hc)
      have hslice : Heap.slice (insert (a.limit base) (a.cells base \ {a.address base r})) w
          (a.address base r') = some (w (a.address base r')) := by
        simp [Heap.slice, hmem]
      rw [hslice]
      exact congrArg some (hwv r')
    · intro x
      by_cases hx : x = a.address base r
      · right
        subst x
        simp [Heap.slice, addr_not_mem_insert_sdiff a base r]
      · left
        simp [Heap.slice, hx]
    · rw [hw]
      funext x
      by_cases hx : x = a.address base r
      · subst x
        have hmemA : a.address base r ∈ insert (a.limit base) (a.cells base) :=
          addr_mem_insert a base r
        have hnmemA : a.address base r ∉
            insert (a.limit base) (a.cells base \ {a.address base r}) :=
          addr_not_mem_insert_sdiff a base r
        rw [slice_or_merge (a.address base r) (disjoint_addr_sdiff a base r)]
        simp only [Heap.slice, ite_eq_left hmemA,
          ite_eq_left (Finset.mem_singleton.mpr rfl), ite_eq_right hnmemA]
        exact congrArg some (hwv r)
      · have hnotA : x ∉ ({a.address base r} : Finset ℕ) := by
          intro hc
          exact hx (Finset.mem_singleton.mp hc)
        by_cases hm : x ∈ insert (a.limit base) (a.cells base)
        · have hm2 : x ∈ insert (a.limit base) (a.cells base \ {a.address base r}) :=
            (mem_insert_sdiff hx).mpr hm
          rw [slice_or_merge x (disjoint_addr_sdiff a base r)]
          simp only [Heap.slice, ite_eq_right hnotA, ite_eq_left hm2, ite_eq_left hm]
        · have hm2 : x ∉ insert (a.limit base) (a.cells base \ {a.address base r}) := by
            intro hh
            exact hm ((mem_insert_sdiff hx).mp hh)
          rw [slice_or_merge x (disjoint_addr_sdiff a base r)]
          simp only [Heap.slice, ite_eq_right hnotA, ite_eq_right hm2, ite_eq_right hm]
  · rintro ⟨l, rr, hl, hrr, hd, he⟩
    simp only [pointsTo] at hl
    simp only [RegsExcept] at hrr
    rcases hrr with ⟨⟨w, hw⟩, hvals⟩
    subst l
    subst rr
    refine ⟨?_, ?_⟩
    · refine ⟨fun x => if x = a.address base r then v r else w x, ?_⟩
      rw [he]
      funext x
      by_cases hx : x = a.address base r
      · subst x
        have hmemA : a.address base r ∈ insert (a.limit base) (a.cells base) :=
          addr_mem_insert a base r
        rw [slice_or_merge (a.address base r) (disjoint_addr_sdiff a base r)]
        simp only [Heap.slice, Finset.sdiff_empty, eq_self, ite_true,
          ite_eq_left (Finset.mem_singleton.mpr rfl), ite_eq_left hmemA]
      · have hnotA : x ∉ ({a.address base r} : Finset ℕ) := by
          intro hc
          exact hx (Finset.mem_singleton.mp hc)
        by_cases hm : x ∈ insert (a.limit base) (a.cells base)
        · have hm2 : x ∈ insert (a.limit base) (a.cells base \ {a.address base r}) :=
            (mem_insert_sdiff hx).mpr hm
          rw [slice_or_merge x (disjoint_addr_sdiff a base r)]
          simp only [Heap.slice, Finset.sdiff_empty, ite_eq_right hnotA, ite_eq_left hm2,
            ite_eq_left hm, ite_eq_right hx]
        · have hm2 : x ∉ insert (a.limit base) (a.cells base \ {a.address base r}) := by
            intro hh
            exact hm ((mem_insert_sdiff hx).mp hh)
          rw [slice_or_merge x (disjoint_addr_sdiff a base r)]
          simp only [Heap.slice, Finset.sdiff_empty, ite_eq_right hnotA, ite_eq_right hm2,
            ite_eq_right hm, ite_eq_right hx]
    · intro r'
      intro _
      by_cases hr : r' = r
      · subst r'
        have hnmemA : a.address base r ∉
            insert (a.limit base) (a.cells base \ {a.address base r}) :=
          addr_not_mem_insert_sdiff a base r
        rw [he]
        dsimp only
        have hl' : Heap.slice ({a.address base r} : Finset ℕ) (fun _ => v r)
            (a.address base r) = some (v r) := by
          simp only [Heap.slice, ite_eq_left (Finset.mem_singleton.mpr rfl)]
        have hr' : Heap.slice (insert (a.limit base) (a.cells base \ {a.address base r})) w
            (a.address base r) = none := by
          simp only [Heap.slice, ite_eq_right hnmemA]
        rw [hl', hr']
        simp
      · have hne' : a.address base r' ≠ a.address base r := by
          intro hcon
          exact hr (a.address_injective base hcon)
        have hne'' : a.address base r' ∉ ({a.address base r} : Finset ℕ) := by
          intro hc
          exact hne' (Finset.mem_singleton.mp hc)
        rw [he]
        dsimp only
        have hl' : Heap.slice ({a.address base r} : Finset ℕ) (fun _ => v r)
            (a.address base r') = none := by
          simp only [Heap.slice, ite_eq_right hne'']
        rw [hl']
        rw [hvals r' hne'']
        simp

def bankFootprint {V : Type} (a : Allocation V) (base : ℕ) := insert (a.limit base) (a.cells base)

theorem bank_range_disjoint {V : Type} (a : Allocation V) (base p n : ℕ) (hp : a.limit base < p) :
    Disjoint (bankFootprint a base) (cellRange p n) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact (Nat.not_le_of_gt hp) (Finset.mem_Ico.mp hj).1
  · have h₁ := (Finset.mem_Ico.mp hi).2; have h₂ := (Finset.mem_Ico.mp hj).1; omega

theorem range_disjoint {p q n k : ℕ} (le : p+n ≤ q) : Disjoint (cellRange p n) (cellRange q k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have := (Finset.mem_Ico.mp ha).2; have := (Finset.mem_Ico.mp hb).1; omega

def readArray (m : Memory) (p n : ℕ) : List ℤ := List.ofFn fun i : Fin n => m (p+i.val)

noncomputable def pack (d : Finset ℕ) (v : ℕ → ℤ) : Memory :=
  d.sum fun i => Finsupp.single i (v i)
noncomputable def bankMemory {V : Type} (a : Allocation V) (base : ℕ) (v : V → ℤ) : Memory := by
  classical
  exact pack (a.cells base) fun i => if h : ∃ r, a.address base r = i then v h.choose else 0
noncomputable def arrayMemory (p : ℕ) (xs : List ℤ) : Memory :=
  pack (cellRange p xs.length) fun i => xs[i-p]?.getD 0

end LinftySVP.Layered
