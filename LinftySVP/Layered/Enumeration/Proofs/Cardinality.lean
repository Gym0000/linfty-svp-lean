import LinftySVP.Lattice.Shortest
import LinftySVP.Algorithm.Specification
import LinftySVP.Implementation.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cardinality bound for all ℓ∞-shortest lattice vectors

For a nonsingular rational basis `B` in positive dimension `n`, let
`X = shortestSet B ∪ {0}`. Mapping each vector in `X` to its unique integer
basis coordinates modulo `3` injects `X` into `Fin n → ZMod 3`, yielding
finiteness of `shortestSet B` and the sharp bound `|S_∞| ≤ 3^n - 1`.
-/

namespace LinftySVP.Layered.Enumeration

open Algorithm

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℚ

/-- Set of all nonzero lattice vectors attaining the exact infinity minimum. -/
def shortestSet (B : RationalBasis n) : Set (Vec n) :=
  {v | IsShortestInfinity B v}

/-- Union of all ℓ∞-shortest vectors with the origin. -/
def shortestWithZero (B : RationalBasis n) : Set (Vec n) :=
  {v | IsShortestInfinity B v ∨ v = 0}

/-- Integer basis coordinates recovered via the exact rational inverse. -/
def coord (B : RationalBasis n) (v : Vec n) : Fin n → ℤ :=
  fun i => (Implementation.rationalCoordinates B v i).num

/-- Coordinatewise modulo-3 residue class representing `L / 3L`. -/
def residue (B : RationalBasis n) (_hb : ValidInput B)
    (x : shortestWithZero B) : Fin n → ZMod 3 :=
  fun i => (coord B x.1 i : ZMod 3)

private theorem mem_lattice_of_mem_shortestWithZero {B : RationalBasis n}
    {v : Vec n} (hv : v ∈ shortestWithZero B) : v ∈ lattice B := by
  rcases hv with hv | rfl
  · exact hv.1
  · exact zero_mem_lattice B

private theorem infNorm_le_of_mem_shortestWithZero {B : RationalBasis n}
    {v : Vec n} (hv : v ∈ shortestWithZero B) :
    infNorm v ≤ shortestLength B := by
  rcases hv with hv | rfl
  · exact hv.infNorm_eq_shortestLength.le
  · rw [infNorm_zero]
    exact shortestLength_nonneg B

private theorem coord_latticeMap {B : RationalBasis n} (hB : B.det ≠ 0)
    (z : Fin n → ℤ) : coord B (latticeMap B z) = z := by
  ext i
  unfold coord
  rw [Implementation.rationalCoordinates_latticeMap B hB]
  exact Rat.num_intCast (z i)

private theorem latticeMap_coord {B : RationalBasis n} (hB : B.det ≠ 0)
    {v : Vec n} (hv : v ∈ lattice B) : latticeMap B (coord B v) = v := by
  obtain ⟨z, rfl⟩ := (mem_lattice_iff B v).mp hv
  rw [coord_latticeMap hB]

theorem shortestWithZero_mod3_injective (B : RationalBasis n) (hb : ValidInput B) :
    Function.Injective (residue B hb) := by
  intro x y hres
  by_contra hne
  let a : Fin n → ℤ := coord B x.1
  let b : Fin n → ℤ := coord B y.1
  have hx_lat : latticeMap B a = x.1 :=
    latticeMap_coord hb.2 (mem_lattice_of_mem_shortestWithZero x.2)
  have hy_lat : latticeMap B b = y.1 :=
    latticeMap_coord hb.2 (mem_lattice_of_mem_shortestWithZero y.2)
  let c : Fin n → ℤ := fun i => (b i - a i) / 3
  have hba : b - a = (3 : ℕ) • c := by
    ext i
    have hdvd : (3 : ℤ) ∣ b i - a i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) (b i) 3).mp (congrFun hres i)
    change b i - a i = 3 * ((b i - a i) / 3)
    omega
  let w : Vec n := latticeMap B c
  have hyx : y.1 - x.1 = (3 : ℕ) • w := by
    calc
      y.1 - x.1 = latticeMap B b - latticeMap B a := by rw [hx_lat, hy_lat]
      _ = latticeMap B (b - a) := (map_sub (latticeMap B) b a).symm
      _ = latticeMap B ((3 : ℕ) • c) := by rw [hba]
      _ = (3 : ℕ) • w := map_nsmul (latticeMap B) 3 c
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply sub_ne_zero.mpr (fun h => hne (Subtype.ext h.symm))
    rw [hyx, hw0, smul_zero]
  have hw_ge : shortestLength B ≤ infNorm w :=
    shortestLength_le_infNorm ⟨c, rfl⟩ hw_ne
  have h3w : 3 * infNorm w = infNorm (y.1 - x.1) := by
    rw [hyx, ← Nat.cast_smul_eq_nsmul ℚ 3 w]
    change (3 : ℝ) * ‖w‖ = ‖(3 : ℚ) • w‖
    rw [norm_smul, ← Rat.norm_cast_real]
    simp
  have hsub_le : infNorm (y.1 - x.1) ≤ 2 * shortestLength B := by
    have htri : infNorm (y.1 - x.1) ≤ infNorm y.1 + infNorm x.1 :=
      norm_sub_le y.1 x.1
    have hx_le := infNorm_le_of_mem_shortestWithZero x.2
    have hy_le := infNorm_le_of_mem_shortestWithZero y.2
    linarith
  have hpos : 0 < shortestLength B := shortestLength_pos B hb.1 hb.2
  linarith

theorem shortestWithZero_finite (B : RationalBasis n) (hb : ValidInput B) :
    (shortestWithZero B).Finite :=
  Finite.of_injective (residue B hb) (shortestWithZero_mod3_injective B hb)

theorem shortestSet_finite (B : RationalBasis n) (hb : ValidInput B) :
    (shortestSet B).Finite :=
  (shortestWithZero_finite B hb).subset (fun _ hv => Or.inl hv)

theorem shortest_card_le (B : RationalBasis n) (hb : ValidInput B) :
    Nat.card {v : Vec n // IsShortestInfinity B v} ≤ 3 ^ n - 1 := by
  classical
  have hfinS := shortestSet_finite B hb
  have hfinX := shortestWithZero_finite B hb
  let sS : Finset (Vec n) := hfinS.toFinset
  let sX : Finset (Vec n) := hfinX.toFinset
  have hsX_eq : sX = insert 0 sS := by
    ext v
    simp only [sX, sS, Set.Finite.mem_toFinset, shortestWithZero, shortestSet,
      Set.mem_ofPred_eq, Finset.mem_insert, or_comm]
  have h0_notMem : (0 : Vec n) ∉ sS := by
    simp only [sS, Set.Finite.mem_toFinset, shortestSet, Set.mem_ofPred_eq]
    intro h0
    exact h0.2.1 rfl
  have hcard_insert : sX.card = sS.card + 1 := by
    rw [hsX_eq, Finset.card_insert_of_notMem h0_notMem]
  let f : sX → (Fin n → ZMod 3) := fun v =>
    residue B hb ⟨v.1, hfinX.mem_toFinset.mp v.2⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (Subtype.mk.inj (shortestWithZero_mod3_injective B hb huv))
  have hcard_le : sX.card ≤ 3 ^ n := by
    simpa [Fintype.card_coe, ZMod.card] using Fintype.card_le_of_injective f hf_inj
  let e : {v : Vec n // IsShortestInfinity B v} ≃ sS :=
    { toFun := fun v => ⟨v.1, hfinS.mem_toFinset.mpr v.2⟩
      invFun := fun v => ⟨v.1, hfinS.mem_toFinset.mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcardS : Nat.card {v : Vec n // IsShortestInfinity B v} = sS.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

theorem shortestSet_fintype_card_le (B : RationalBasis n) (hb : ValidInput B)
    [Fintype (shortestSet B)] : Fintype.card (shortestSet B) ≤ 3 ^ n - 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact shortest_card_le B hb

end LinftySVP.Layered.Enumeration
