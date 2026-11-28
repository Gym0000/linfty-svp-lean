import LinftySVP.Layered.Impl.ReduceBasis.MVEnumPopCreditV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open C5 FasterSVP.GDD26

abbrev ParitySpace (d : ℕ) := Fin d → ZMod 2
def digits {d} (z : Coeff d) : ParitySpace d := fun i => (z i : ZMod 2)
def liftDigits {d} (x : ParitySpace d) : Coeff d := fun i => (x i).val

@[simp] theorem digits_lift {d} (x : ParitySpace d) : digits (liftDigits x) = x := by
  funext i
  simp [digits,liftDigits]

@[simp] theorem digits_add {d} (x y : Coeff d) : digits (x+y)=digits x+digits y := by
  funext i; simp [digits]

@[simp] theorem digits_neg {d} (x : Coeff d) : digits (-x)=digits x := by
  funext i
  change ((-x i : ℤ) : ZMod 2)=_
  rw [Int.cast_neg]
  exact (by decide : ∀ a : ZMod 2, -a=a) _

open private C5.acute_induction C5.parity_digit C5.parity_of_digits C5.parity_bound
  from LinftySVP.Layered.Proofs.C5.Voronoi
open private C5.parity_surjective from LinftySVP.Layered.Proofs.C5.Cost

theorem key_iff {d} {x y : Coeff d} : parity x=parity y ↔ digits x=digits y := by
  constructor
  · intro e
    funext i
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (C5.parity_digit e i)
  · intro e
    exact C5.parity_of_digits (fun i => (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun e i))

def paritySlot {d} (x : ParitySpace d) : Fin (2^d) := ⟨parity (liftDigits x),C5.parity_bound _⟩

@[simp] theorem at_digits {d} (z : Coeff d) : (paritySlot (digits z)).val=parity z :=
  key_iff.mpr (digits_lift _)

theorem paritySlot_bijective (d : ℕ) : Function.Bijective (@paritySlot d) := by
  constructor
  · intro a b eq
    have e := key_iff.mp (show parity (liftDigits a)=parity (liftDigits b) from congrArg Fin.val eq)
    simpa only [digits_lift] using e
  · intro i
    obtain ⟨z,hz⟩ := C5.parity_surjective (d := d) i.val i.isLt
    exact ⟨digits z,Fin.ext ((at_digits z).trans hz)⟩

theorem facets_span {m d} (B : Mat m d) (rank : FullColRank B) (V : List (Coeff d)) (facets : Facets B V) :
    Submodule.span (ZMod 2) (digits '' {z | z ∈ V}) = ⊤ := by
  let S := Submodule.span (ZMod 2) (digits '' {z | z ∈ V})
  have cover (z : Coeff d) : digits z ∈ S := by
    apply C5.acute_induction rank (P := fun x => digits x ∈ S) _ _ _ z
    · rw [show digits (0 : Coeff d)=0 by ext; simp [digits]]; exact S.zero_mem
    · intro v vr
      exact Submodule.subset_span ⟨v,(facets.2 v).mpr vr,rfl⟩
    · intro a b _ _ _ ha hb
      rw [digits_add]; exact S.add_mem ha hb
  apply top_unique
  intro x _
  simpa only [digits_lift] using cover (liftDigits x)

/-- Settled starting keys whose translate is still outside the settled set. -/
def leaving {d} (S : Finset (ParitySpace d)) (x : ParitySpace d) :=
  S.filter (fun a => a+x ∉ S)

private theorem boundary_add {d} (S : Finset (ParitySpace d)) (x y : ParitySpace d) :
    (leaving S (x+y)).card ≤ (leaving S x).card+(leaving S y).card := by
  classical
  let A := leaving S (x+y)
  let p := fun a : ParitySpace d => a+x ∉ S
  have first : A.filter p ⊆ leaving S x := by
    intro a h
    obtain ⟨hA,miss⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,miss⟩
  have second : (A.filter (fun a => ¬p a)).card ≤ (leaving S y).card := by
    apply Finset.card_le_card_of_injOn (fun a => a+x)
    · intro a h
      obtain ⟨hA,ok⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨by simpa [p] using ok,?_⟩
      simpa only [add_assoc] using (Finset.mem_filter.mp hA).2
    · intro a _ b _ e; exact add_right_cancel e
  have sum := Finset.card_filter_add_card_filter_not (s := A) p
  exact sum ▸ Nat.add_le_add (Finset.card_le_card first) second

private theorem boundary_sum {d} (S : Finset (ParitySpace d)) (xs : Finset (ParitySpace d))
    (f : ParitySpace d → ParitySpace d) :
    (leaving S (∑ v ∈ xs, f v)).card ≤ ∑ v ∈ xs, (leaving S (f v)).card := by
  classical
  induction xs using Finset.induction_on with
  | empty => simp [leaving]
  | @insert x xs nx ih =>
    rw [Finset.sum_insert nx,Finset.sum_insert nx]
    exact (boundary_add S _ _).trans (Nat.add_le_add_left ih _)

theorem total_boundary {d} (S : Finset (ParitySpace d)) :
    ∑ g : ParitySpace d, (leaving S g).card = S.card*(2^d-S.card) := by
  classical
  have size : Fintype.card (ParitySpace d)=2^d := by simp [ParitySpace,ZMod.card]
  have row (a : ParitySpace d) :
      (∑ g : ParitySpace d, if a+g ∉ S then 1 else 0 : ℕ) = 2^d-S.card := by
    calc
      _ = ∑ b : ParitySpace d, if b ∉ S then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
      _ = (Finset.univ \ S).card := by
        rw [←Finset.card_filter]
        congr 1; ext b; simp
      _ = _ := by simp [Finset.card_sdiff,size]
  simp only [leaving,Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [row,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

/-- Binary span gives paths of at most d facet translations between arbitrary
keys. Counting their exits bounds every order of settled keys, including ties. -/
theorem frontier_product {m d} (B : Mat m d) (rank : FullColRank B) (V : List (Coeff d))
    (facets : Facets B V) (S : Finset (ParitySpace d)) (bound : ℕ)
    (edge : ∀ v ∈ V, (leaving S (digits v)).card ≤ bound) :
    S.card*(2^d-S.card) ≤ 2^d*(d*bound) := by
  classical
  let R : Set (ParitySpace d) := digits '' {v | v∈V}
  have spans : Submodule.span (ZMod 2) R=⊤ := facets_span B rank V facets
  have dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) R)=d := by
    rw [spans,finrank_top]; simp [ParitySpace]
  have all (g : ParitySpace d) : (leaving S g).card ≤ d*bound := by
    have mem : g ∈ Submodule.span (ZMod 2) R := by rw [spans]; trivial
    obtain ⟨c,small,inside,eq⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp mem
    have large := boundary_sum S c.support (fun v => c v • v)
    rw [←eq]
    apply large.trans
    calc
      _ ≤ ∑ _ ∈ c.support, bound := by
        apply Finset.sum_le_sum
        intro v hv
        have nz := Finsupp.mem_support_iff.mp hv
        have one : c v=1 := by
          have casesTwo : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
          exact (casesTwo (c v)).resolve_left nz
        obtain ⟨u,hu,rfl⟩ := inside hv
        simpa only [one,one_smul] using edge u hu
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (small.trans_eq dim)
  rw [←total_boundary]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => all g)
  simpa [ParitySpace,ZMod.card] using sum

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
