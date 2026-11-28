import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInBody

/-! Model facts used by the explicit operand allowance: every coefficient
vector stored in the VEnum table, including the CVPP seed, has width at most
the model peak of the enumeration, and the ledger words grow monotonically. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private C5.pop_spec C5.PopSpec C5.slot C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi

theorem bind_peak {α β} (x : C5.Run α) (f : α → C5.Run β) : (x >>= f).peak=max x.peak (f x.out).peak := rfl
theorem bind_out {α β} (x : C5.Run α) (f : α → C5.Run β) : (x >>= f).out=(f x.out).out := rfl
theorem bind_localOps {α β} (x : C5.Run α) (f : α → C5.Run β) :
    (x >>= f).localOps=x.localOps+(f x.out).localOps := rfl

theorem zwidth_add {d} (u v : Coeff d) : zwidth (u+v) ≤ zwidth u+zwidth v := MV.zwidth_add u v

/-- All stored coefficient vectors have width at most `P`. -/
def TableW {d} (A : Table d) (P : ℕ) : Prop := ∀ z∈tableValues A, zwidth z ≤ P

theorem TableW.mono {d} {A : Table d} {P Q : ℕ} (h : TableW A P) (le : P ≤ Q) : TableW A Q :=
  fun z hz => (h z hz).trans le

theorem mem_tableValues_iff {d} (A : Table d) (z : Coeff d) :
    z∈tableValues A ↔ ∃ b, some (z,b)∈A.toList := by
  unfold tableValues
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp h
    cases e with
    | none => simp at eq
    | some p => obtain ⟨z',b⟩ := p; simp at eq; subst eq; exact ⟨b,he⟩
  · rintro ⟨b,hb⟩
    exact List.mem_filterMap.mpr ⟨_,hb,rfl⟩

theorem TableW.set {d} {A : Table d} {P : ℕ} (h : TableW A P) (j : ℕ) {z : Coeff d} (b : Bool)
    (hz : zwidth z ≤ P) : TableW (A.setIfInBounds j (some (z,b))) P := by
  intro x hx
  obtain ⟨c,hc⟩ := (mem_tableValues_iff _ _).mp hx
  rw [Array.toList_setIfInBounds] at hc
  rcases List.mem_or_eq_of_mem_set hc with mem|eq
  · exact h x ((mem_tableValues_iff _ _).mpr ⟨c,mem⟩)
  · simp only [Option.some.injEq,Prod.mk.injEq] at eq
    rw [eq.1]; exact hz

theorem relax_tableW {m d} (B : Mat m d) (t : Point m) (u : Coeff d) (lo : ℚ) (A : Table d) (v : Coeff d)
    {P : ℕ} (h : TableW A P) : TableW (C5.relax B t u lo A v).out (max P (C5.relax B t u lo A v).peak) := by
  have e : (vectorView (u+v)).read=u+v := by funext i; simp [vectorView]
  have zw := zwidth_add u v
  simp only [C5.relax,C5.arithmetic,e]
  split_ifs
  · exact (h.mono (le_max_left _ _)).set _ _ (le_max_of_le_right (by omega))
  · exact h.mono (le_max_left _ _)

theorem relaxes_tableW {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (q : ℚ) (V : List (Coeff d)) :
    ∀ (A : Table d) (P : ℕ), TableW A P →
      TableW (V.foldlM (C5.relax B t z q) A).out (max P (V.foldlM (C5.relax B t z q) A).peak) := by
  induction V with
  | nil => intro A P h; exact h.mono (le_max_left _ _)
  | cons v vs ih =>
    intro A P h
    rw [List.foldlM_cons]
    have rest := ih _ _ (relax_tableW B t z q A v h)
    rw [bind_out,bind_peak]
    exact rest.mono (by omega)

theorem popped_mem {m d} {B : Mat m d} {t : Point m} {A : Table d} {j : ℕ} {q : ℚ} {z : Coeff d}
    (h : (C5.popIndex B t A).out=some (j,q,z)) : z∈tableValues A := by
  have spec := C5.pop_spec B t A
  rw [h] at spec
  have hit : A[j]?.join=some (z,true) := spec.1
  rcases e : A[j]? with _|x
  · simp [e] at hit
  · simp only [e,Option.join_some] at hit
    subst hit
    exact (mem_tableValues_iff _ _).mpr ⟨true,Array.mem_toList_iff.mpr (Array.mem_of_getElem? e)⟩

theorem loop_tableW {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (k : ℕ) :
    ∀ (A : Table d) (P : ℕ), TableW A P →
      TableW (C5.enumerateLoop B V t k A).out (max P (C5.enumerateLoop B V t k A).peak) := by
  induction k with
  | zero => intro A P h; exact h.mono (le_max_left _ _)
  | succ k ih =>
    intro A P h
    cases e : (C5.popIndex B t A).out with
    | none =>
      rw [Enum.stopped_model B V t k A e]
      exact h.mono (le_max_left _ _)
    | some x =>
      obtain ⟨j,q,z⟩ := x
      rw [Enum.more_model B V t k A j q z e]
      have r := ih _ _ (relaxes_tableW B t z q V _ _ (h.set j false (h z (popped_mem e))))
      exact r.mono (by simp only [Enum.around] at *; omega)

theorem foldlM_charge {β : Type} (g : β → ℕ → C5.Run β) (i W : ℕ) (hg : ∀ b, W ≤ (g b i).peak) :
    ∀ (L : List ℕ) (b : β), i∈L → W ≤ (L.foldlM g b).peak := by
  intro L
  induction L with
  | nil => intro b mem; cases mem
  | cons x xs ih =>
    intro b mem
    rw [List.foldlM_cons,bind_peak]
    rcases List.mem_cons.mp mem with rfl|mem
    · exact le_max_of_le_left (hg b)
    · exact le_max_of_le_right (ih _ mem)

/-- The seed slot is live, so the first pending scan charges its width. -/
theorem popIndex_charge {m d} (B : Mat m d) (t : Point m) (A : Table d) (i : ℕ) (z : Coeff d)
    (hit : A[i]?.join=some (z,true)) (lt : i<A.size) : zwidth z ≤ (C5.popIndex B t A).peak := by
  unfold C5.popIndex
  apply foldlM_charge _ i _ _ _ none (List.mem_range.mpr lt)
  intro b
  simp only [hit,C5.arithmetic]
  omega

theorem seed_tableW {d} (z : Coeff d) : TableW (Enum.seedTable z) (zwidth z) := by
  intro x hx
  obtain ⟨c,hc⟩ := (mem_tableValues_iff _ _).mp hx
  rw [Enum.seedTable,Array.toList_setIfInBounds] at hc
  rcases List.mem_or_eq_of_mem_set hc with mem|eq
  · simp at mem
  · simp only [Option.some.injEq,Prod.mk.injEq] at eq
    rw [eq.1]

theorem seed_charge {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (z : Coeff d) :
    zwidth z ≤ (Enum.enumeration B V t z).peak := by
  have inside : C5.parity z<2^d := C5.parity_bound z
  unfold Enum.enumeration
  obtain ⟨k,hk⟩ : ∃ k, 2^d=k+1 := ⟨2^d-1,by have := Nat.one_le_two_pow (n := d); omega⟩
  rw [hk]
  have hit : (Enum.seedTable z)[C5.parity z]?.join=some (z,true) := by
    simp [Enum.seedTable,inside]
  have c := popIndex_charge B t (Enum.seedTable z) _ z hit (by simpa [Enum.seedTable] using inside)
  cases e : (C5.popIndex B t (Enum.seedTable z)).out with
  | none => rw [Enum.stopped_model B V t k _ e]; exact c
  | some x =>
    obtain ⟨j,q,w⟩ := x
    rw [Enum.more_model B V t k _ j q w e]
    simp only
    omega

theorem enumerate_peak {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    (C5.enumerate B V t).peak=max (C5.cvp B V t).peak (Enum.enumeration B V t (C5.cvp B V t).out).peak := by
  change max _ (C5.enumerateFrom B V t _).peak=_
  rw [Enum.from_model]

theorem enumerate_out_tableW {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    ∀ z∈tableValues (Enum.enumeration B V t (C5.cvp B V t).out).out, zwidth z ≤ (C5.enumerate B V t).peak := by
  have sc := seed_charge B V t (C5.cvp B V t).out
  have pe := enumerate_peak B V t
  intro x hx
  have := (loop_tableW B V t (2^d) (Enum.seedTable (C5.cvp B V t).out) _ (seed_tableW _)) x hx
  change zwidth x ≤ max (zwidth (C5.cvp B V t).out) (Enum.enumeration B V t (C5.cvp B V t).out).peak at this
  omega

theorem cvp_out_width {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    zwidth (C5.cvp B V t).out ≤ (C5.enumerate B V t).peak := by
  have sc := seed_charge B V t (C5.cvp B V t).out
  have pe := enumerate_peak B V t
  omega

theorem enumerate_localOps {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    (C5.enumerate B V t).localOps=(C5.cvp B V t).localOps+(Enum.setupFee d+
      (Enum.enumeration B V t (C5.cvp B V t).out).localOps) := by
  change _+(C5.enumerateFrom B V t _).localOps=_
  rw [Enum.from_model]

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
