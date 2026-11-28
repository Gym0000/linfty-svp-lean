/-
# The Miller-Rabin error bound: at most a quarter of the bases are strong liars

This file discharges the project obligation field millerRabinError : MillerRabinError
(LinftySVP/Layered/Main/Obligations.lean, definition in
LinftySVP/Layered/Main/Model.lean).

## Source and licence

The counting argument is ported from

  Hanwen Zhu, miller-rabin, https://github.com/hanwenzhu/miller-rabin (Apache-2.0),
  file MillerRabin/StrongProbable.lean (the theorem SPP.card_le_of_not_prime and the
  probability theorem SPP.measure_le_of_not_prime), together with the support files
  MillerRabin/Val2.lean, MillerRabin/Lemmas.lean, MillerRabin/FermatProbable.lean and
  the MillerRabin/Mathlib helper files identified below.

  Copyright 2023 Hanwen Zhu.  Licensed under the Apache License, Version 2.0;
  see https://www.apache.org/licenses/LICENSE-2.0.

The port keeps the upstream structure: SPP n a is the statement that a is a strong
probable prime to base a modulo n (Def. 2.3 of Conrad notes, as cited upstream), the
subgroup nonwitnessGroup n of the strong liars, and the counting theorem
card_le_of_not_prime: for odd composite n (with the exception of n = 9, which is
computed separately) at most a quarter of the nonzero residues are strong liars.

## Adaptation to this project Mathlib

* val2 and oddPart are upstream ones (padicValNat 2 n and n / 2 ^ val2 n); the bridge to
  the project strongBase uses Nat.factorization_def to identify
  (p-1).factorization 2 with val2 (p-1).
* The Decidable instance for SPP uses decidable_of_iff (upstream used propext), so that
  decide can evaluate it.
* Subgroup.relindex was renamed Subgroup.relIndex in current Mathlib, and
  Subgroup.two_mul_card_le_card_of_lt is re-proved here.
* The probability theorem is stated in the counting form 4 * count <= n-1; upstream states
  the same bound as the measure of the event under the uniform distribution on the nonzero
  residues, i.e. count / (n-1) <= 1/4.
* Upstream native_decide sanity checks are removed (this project forbids native_decide).

No external result is used: the argument is internal to Lean and Mathlib, and the only
axioms relied on are propext, Classical.choice and Quot.sound.
-/

import LinftySVP.Layered.Main.Model

noncomputable section

/-! ### Ported helper file: MillerRabin/Mathlib/Algebra/Group/Hom/Basic.lean -/

/-! ### Ported helper file: MillerRabin/Mathlib/Algebra/Ring/Int/Parity.lean -/

variable {α : Type*}

section GroupWithZero

/-!
These generalize `Odd.neg_zpow` and `Odd.neg_one_zpow` to `GroupWithZero` (does not require `Add α`).

TODO: replace `Odd.neg_zpow` with `Odd.neg_zpow₀` in mathlib,
and similarly for `Odd.neg_one_zpow` with `Odd.neg_one_zpow₀`.
-/

variable [GroupWithZero α] [HasDistribNeg α] {n : ℤ}

end GroupWithZero

section Group

/-! This version of `Odd.neg_zpow` and `Odd.neg_one_zpow` does not require `Zero α`. -/

variable [Group α] [HasDistribNeg α] {n : ℤ}

theorem Odd.neg_zpow' (h : Odd n) (a : α) : (-a) ^ n = -a ^ n := by
  obtain ⟨k, rfl⟩ := h
  simp_rw [zpow_add_one, zpow_mul, zpow_two, neg_mul_neg, neg_mul_eq_mul_neg]

theorem Odd.neg_one_zpow' (h : Odd n) : (-1 : α) ^ n = -1 := by rw [h.neg_zpow', one_zpow]

end Group

/-! ### Ported helper file: MillerRabin/Mathlib/Algebra/Group/Subgroup/Lattice.lean -/

@[simp]
lemma Subgroup.mem_closure_neg_one {α : Type*} [Group α] [HasDistribNeg α] {a : α} :
    a ∈ Subgroup.closure {-1} ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    obtain ⟨n, h⟩ := Subgroup.mem_closure_singleton.mp h
    rcases n.even_or_odd with hn | hn
    · left
      simpa [hn.neg_one_zpow] using h.symm
    · right
      simpa [hn.neg_one_zpow'] using h.symm
  · rintro (h | h) <;> simp [h]

/-! ### Ported helper file: MillerRabin/Mathlib/Data/ZMod/Basic.lean -/

namespace ZMod

@[simp]
lemma fst_chineseRemainder {m n : ℕ} {x : ZMod (m * n)} (h : m.Coprime n) :
    (ZMod.chineseRemainder h x).1 = x.cast := by
  simp [ZMod.chineseRemainder]

@[simp]
lemma snd_chineseRemainder {m n : ℕ} {x : ZMod (m * n)} (h : m.Coprime n) :
    (ZMod.chineseRemainder h x).2 = x.cast := by
  simp [ZMod.chineseRemainder]

end ZMod

/-! ### Ported helper file: MillerRabin/Mathlib/Data/ZMod/Units.lean -/

namespace ZMod

/--
The Chinese remainder theorem for units.
TODO: merge to mathlib and also refactor e.g. proof of `Nat.totient_mul`,
`isCyclic_units_four_mul_iff`, `isCyclic_units_two_mul_iff_of_odd`,
`not_isCyclic_units_of_mul_coprime`.
-/
def chineseRemainderₓ {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

@[simp]
lemma fst_chineseRemainderₓ {m n : ℕ} {x : (ZMod (m * n))ˣ} (h : m.Coprime n) :
    (chineseRemainderₓ h x).1 = unitsMap (dvd_mul_right m n) x :=
  Units.ext (fst_chineseRemainder h)

lemma fst_comp_chineseRemainderₓ {m n : ℕ} (h : m.Coprime n) :
    (MonoidHom.fst (ZMod m)ˣ (ZMod n)ˣ).comp (chineseRemainderₓ h) =
      unitsMap (dvd_mul_right m n) := by ext; simp

@[simp]
lemma unitsMap_chineseRemainderₓ_symm {m n : ℕ} {x : (ZMod m)ˣ} {y : (ZMod n)ˣ}
    (h : m.Coprime n) :
    (unitsMap (dvd_mul_right m n)) ((chineseRemainderₓ h).symm (x, y)) = x := by
  rw [← fst_comp_chineseRemainderₓ h]; simp

@[simp]
lemma snd_chineseRemainderₓ {m n : ℕ} {x : (ZMod (m * n))ˣ} (h : m.Coprime n) :
    (chineseRemainderₓ h x).2 = unitsMap (dvd_mul_left n m) x :=
  Units.ext (snd_chineseRemainder h)

lemma snd_comp_chineseRemainderₓ {m n : ℕ} (h : m.Coprime n) :
    (MonoidHom.snd (ZMod m)ˣ (ZMod n)ˣ).comp (chineseRemainderₓ h) =
      unitsMap (dvd_mul_left n m) :=
  MonoidHom.ext fun _ ↦ snd_chineseRemainderₓ h

@[simp]
lemma unitsMap_chineseRemainderₓ_symm' {m n : ℕ} {x : (ZMod m)ˣ} {y : (ZMod n)ˣ}
    (h : m.Coprime n) :
    (unitsMap (dvd_mul_left n m)) ((chineseRemainderₓ h).symm (x, y)) = y := by
  rw [← snd_comp_chineseRemainderₓ h]; simp

@[simp]
lemma unitsMap_neg {n m : ℕ} (hm : n ∣ m) (x : (ZMod m)ˣ) :
    unitsMap hm (-x) = -unitsMap hm x := by
  simp [unitsMap_def]

end ZMod

/-! ### Ported helper file: MillerRabin/Mathlib/Data/Fintype/Units.lean -/

instance ZMod.fintypeUnits (n : ℕ) : Fintype (ZMod n)ˣ :=
  if hn : n = 0 then
    hn ▸ UnitsInt.fintype
  else
    have : NeZero n := ⟨hn⟩
    inferInstance

/-! ### Ported helper file: MillerRabin/Val2.lean -/

/-!
Lemmas for decomposing `n : ℕ` into `2 ^ val₂ n * oddPart n` where `Odd (oddPart n)`.
-/

open Nat

section NatEqTwoPowMulOdd

abbrev val₂ (n : ℕ) : ℕ :=
  padicValNat 2 n

abbrev oddPart (n : ℕ) : ℕ :=
  n / 2 ^ val₂ n

theorem two_pow_val₂_dvd (n : ℕ) : 2 ^ val₂ n ∣ n :=
  pow_padicValNat_dvd

theorem two_pow_val₂_mul_oddPart (n : ℕ) : 2 ^ val₂ n * oddPart n = n :=
  mul_div_eq_iff_dvd.mpr (two_pow_val₂_dvd n)

variable {n : ℕ}

theorem val₂_of_even [hn : NeZero n] (h : Even n) : 0 < val₂ n :=
  pos_iff_ne_zero.mpr ((dvd_iff_padicValNat_ne_zero hn.out).mp h.two_dvd)

theorem odd_oddPart [hn : NeZero n] : Odd (oddPart n) := by
  have h := pow_succ_padicValNat_not_dvd (p := 2) hn.out
  contrapose! h
  rw [not_odd_iff] at h
  rw [Nat.pow_succ, ← val₂]
  convert mul_dvd_mul_left _ (dvd_of_mod_eq_zero h)
  exact (two_pow_val₂_mul_oddPart n).symm

theorem oddPart_pos [NeZero n] : 0 < oddPart n := odd_oddPart.pos

variable {m : ℕ}

end NatEqTwoPowMulOdd

/-! ### Ported helper file: MillerRabin/Lemmas.lean -/

/-!
Some lemmas for proofs. Some of these should be in mathlib?
-/

open Nat

namespace ZMod

lemma add_mul_prime_pow_pow {p m n : ℕ} (x c : ZMod (p ^ (m + 1))) (hm : 0 < m) (hn : 0 < n) :
    (x + c * p ^ m) ^ n = x ^ n + x ^ (n - 1) * c * p ^ m * n := by
  suffices ((Finset.range (n - 1)).sum fun k ↦
      x ^ k * (c * p ^ m) ^ (n - k) * choose n k) = 0 by
    nth_rw 1 [← show n - 1 + 1 = n by omega]
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [show n - 1 + 1 = n by omega, this, choose_symm hn, show n - (n - 1) = 1 by omega]
    ring
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  ring_nf
  rw [show n - k = 2 + (n - 2 - k) by omega, mul_add, pow_add _ (m * 2)]
  suffices (p : ZMod (p ^ (m + 1))) ^ (m * 2) = 0 by
    simp [this]
  rw [ZMod.natCast_pow_eq_zero_of_le]
  omega

end ZMod

/-- This one is not used and is too specific to put in mathlib -/
lemma exists_pow_prime_dvd_and_coprime {n : ℕ} (hn : 2 ≤ n) :
    ∃ p s k : ℕ, p.Prime ∧ 0 < s ∧ n = p ^ s * k ∧ (p ^ s).Coprime k := by
  let ⟨p, pp, hp⟩ := exists_prime_and_dvd (lt_of_succ_le hn).ne'
  have : Fact p.Prime := ⟨pp⟩
  let s := padicValNat p n
  obtain ⟨k, hk : n = p ^ s * k⟩ := pow_padicValNat_dvd
  use p, s, k, pp, one_le_padicValNat_of_dvd (two_pos.trans_le hn).ne' hp, hk
  apply Coprime.pow_left
  refine (coprime_or_dvd_of_prime pp k).elim id fun h ↦ absurd h ?_
  rw [← mul_dvd_mul_iff_left (pow_ne_zero s pp.ne_zero), ← Nat.pow_succ, ← hk]
  exact pow_succ_padicValNat_not_dvd (two_pos.trans_le hn).ne'

/-- This is too specific to put in mathlib -/
lemma exists_pow_prime_dvd_and_coprime_of_odd {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (hnp : ¬IsPrimePow n) :
    ∃ p s k : ℕ, p.Prime ∧ 0 < s ∧ n = p ^ s * k ∧ (p ^ s).Coprime k ∧ 2 < k ∧ 2 < p ^ s := by
  have ⟨p, s, k, pp, spos, hk, hcoprime⟩ := exists_pow_prime_dvd_and_coprime hn
  use p, s, k, pp, spos, hk, hcoprime
  constructor
  · by_contra
    interval_cases k
    · simp [hk] at hn
    · exact hnp ⟨p, s, pp.prime, spos, by simpa using hk.symm⟩
    · exact ho.not_two_dvd_nat ⟨p ^ s, Nat.mul_comm _ _ ▸ hk⟩
  · apply lt_of_le_of_ne
    · exact (s.le_self_pow spos.ne' 2).trans (Nat.pow_le_pow_left pp.two_le s)
    · exact fun h ↦ ho.not_two_dvd_nat ⟨k, h ▸ hk⟩

lemma Subgroup.two_mul_card_le_card_of_lt {α : Type*} [Group α] {H K : Subgroup α}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have hmul : Nat.card H * H.relIndex K = Nat.card K := by
    simpa using Subgroup.relIndex_mul_relIndex (⊥ : Subgroup α) H K bot_le h.le
  have h2 : 2 ≤ H.relIndex K := by
    by_contra
    interval_cases hrel : H.relIndex K
    · have hzero : Nat.card K = 0 := by
        calc
          Nat.card K = Nat.card H * 0 := hmul.symm
          _ = 0 := Nat.mul_zero _
      exact (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩) hzero
    · exact h.not_ge (Subgroup.relIndex_eq_one.mp hrel)
  calc
    2 * Nat.card H ≤ Nat.card H * H.relIndex K := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (Nat.card H) h2
    _ = Nat.card K := hmul

section FactLTNeZero

/-! Abusing typeclass inference here: -/

instance {n : ℕ} [hn : Fact (1 < n)] : NeZero (n - 1) := ⟨by have := hn.out; omega⟩

end FactLTNeZero

/-! ### Ported helper file: MillerRabin/FermatProbable.lean -/

/-!
# Fermat Probable Primes

References:
- [conrad2016carmichael]
-/

open Nat

/--
`n` is a *Fermat probable prime* to base `a` if `a ^ (n - 1) ≡ 1 (mod n)`.
-/
def FPP (n : ℕ) (a : ZMod n) : Prop :=
  a ^ (n - 1) = 1

namespace FPP

/-- This provides an algorithm for deciding `FPP`. -/
instance decidable {n : ℕ} {a : ZMod n} : Decidable (FPP n a) :=
  decEq _ _

/-- A prime is a Fermat probable prime to any nonzero base. -/
theorem of_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    FPP p a :=
  ZMod.pow_card_sub_one_eq_one ha

-- The upstream native_decide sanity checks on large primes/composites are removed here,
-- because this project forbids native_decide.

theorem orderOf_dvd_sub_one {n : ℕ} {a : ZMod n} (h : FPP n a) :
    orderOf a ∣ n - 1 :=
  orderOf_dvd_of_pow_eq_one h

theorem isUnit {n : ℕ} [hn : Fact (1 < n)] {a : ZMod n} (h : FPP n a) :
    IsUnit a :=
  IsUnit.of_pow_eq_one h (by have := hn.out; omega)

theorem fpp_unit_iff {n : ℕ} {a : (ZMod n)ˣ} :
    FPP n a ↔ a ^ (n - 1) = 1 := by
  rw [Units.ext_iff]
  push_cast
  rfl

/--
`n` is a *Carmichael number* if for all units `a` mod `n`, `a ^ (n - 1) ≡ 1 (mod n)`.

This is Def. 1 of [conrad2016carmichael].
-/
abbrev Carmichael (n : ℕ) : Prop :=
  ∀ a : (ZMod n)ˣ, FPP n a

namespace Carmichael

variable {n : ℕ}

/-- This is (i) of Thm. 5 of [conrad2016carmichael]. -/
theorem odd (hn : 2 < n) (hc : Carmichael n) : Odd n := by
  rw [← not_even_iff_odd]
  rintro ⟨k, rfl⟩
  have hk : Odd (k + k - 1) :=
    Nat.Even.sub_odd (succ_le_of_lt (zero_lt_of_lt hn)) (Even.add_self k) odd_one
  specialize hc (-1)
  rw [Units.coe_neg_one, FPP, hk.neg_one_pow] at hc
  exact @ZMod.neg_one_ne_one _ ⟨hn⟩ hc

/--
This is 1st part of the forward direction of Korselt's criterion (Thm. 2 of [conrad2016carmichael]).
-/
theorem squarefree [hn : NeZero n] (hc : Carmichael n) :
    Squarefree n := by
  rw [squarefree_iff_prime_squarefree]
  simp_rw [Carmichael, fpp_unit_iff] at hc
  contrapose! hc
  obtain ⟨p, pp, m, rfl⟩ := hc
  have : Fact p.Prime := ⟨pp⟩
  have mpos : 0 < m := pos_iff_ne_zero.mpr ((mul_ne_zero_iff.mp hn.out).2)
  let s := padicValNat p m
  obtain ⟨k, hk : m = p ^ s * k⟩ := pow_padicValNat_dvd
  have cop : (p ^ (s + 2)).Coprime k := by
    apply Coprime.pow_left
    refine (coprime_or_dvd_of_prime pp k).elim id fun h ↦ absurd h ?_
    rw [← mul_dvd_mul_iff_left (pow_ne_zero s pp.ne_zero), ← Nat.pow_succ, ← hk]
    exact pow_succ_padicValNat_not_dvd mpos.ne'
  let one_p :=
    ZMod.unitOfCoprime (1 + p) ((coprime_add_self_left.mpr (coprime_one_left p)).pow_right (s + 2))
  let a := (ZMod.chineseRemainderₓ cop).symm (one_p, 1)
  rw [hk, ← mul_assoc, ← pow_two, ← pow_add, add_comm]
  use a
  intro ha
  apply_fun ZMod.unitsMap (dvd_mul_right _ k) at ha
  rw [map_pow, ZMod.unitsMap_chineseRemainderₓ_symm] at ha
  apply_fun ZMod.unitsMap ((pow_dvd_pow_iff_le_right pp.one_lt).mpr le_add_self) at ha
  have pos : 0 < p ^ (s + 2) * k - 1 := Nat.sub_pos_of_lt <| by
    rw [add_comm, pow_add, mul_assoc, Nat.one_lt_mul_iff]
    use sq_pos_of_pos pp.pos, hk ▸ mpos
    left
    exact Nat.one_lt_pow two_ne_zero pp.one_lt
  have : (1 + p : ZMod (p ^ 2)) ^ (p ^ (s + 2) * k - 1) = 1 + p * ↑(p ^ (s + 2) * k - 1) := by
    simpa using ZMod.add_mul_prime_pow_pow 1 1 one_pos pos
  rw [map_pow, map_one, map_one, ZMod.unitsMap_def, Units.ext_iff, Units.val_pow_eq_pow_val,
    Units.coe_map, ZMod.coe_unitOfCoprime, cast_add, cast_one, MonoidHom.coe_coe, map_add, map_one,
    map_natCast, Units.val_one, this, cast_sub (lt_of_lt_pred pos), cast_mul, pow_add p s 2,
    cast_mul, ZMod.natCast_self, mul_zero, zero_mul, zero_sub, cast_one, mul_neg_one,
    add_eq_left, neg_eq_zero, ZMod.natCast_eq_zero_iff] at ha
  suffices 2 ≤ 1 by norm_num at this
  apply (pow_dvd_pow_iff_le_right pp.one_lt).mp
  rwa [pow_one]

/--
This is 2nd part of the forward direction of Korselt's criterion (Thm. 2 of [conrad2016carmichael]).
-/
theorem sub_one_dvd_sub_one {p : ℕ} [NeZero n] [Fact p.Prime] (hc : Carmichael n)
    (hp : p ∣ n) : p - 1 ∣ n - 1 := by
  apply ZMod.card p ▸ (FiniteField.forall_pow_eq_one_iff (ZMod p) (n - 1)).mp
  obtain ⟨k, rfl⟩ := hp
  intro b
  let a := (ZMod.chineseRemainderₓ (coprime_of_squarefree_mul hc.squarefree)).symm (b, 1)
  have ha : a ^ (p * k - 1) = 1 := fpp_unit_iff.mp (hc a)
  apply_fun ZMod.unitsMap (dvd_mul_right _ k) at ha
  rwa [map_pow, map_one, ZMod.unitsMap_chineseRemainderₓ_symm] at ha

/-!
Note, the backward direction of Korselt (if squarefree and `p ∣ n` ⇒ `p - 1 ∣ n - 1`)
is not used hence not proved.
-/

/-- This is (ii) of Thm. 5 of [conrad2016carmichael]. -/
theorem card_primeFactors [hn : Fact (1 < n)] (hc : Carmichael n) (hnp : ¬n.Prime) :
    3 ≤ n.primeFactors.card := by
  by_contra hf
  interval_cases h : n.primeFactors.card
  · have := hn.out
    simp at h
    omega
  · apply hnp
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    convert prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    simpa [hp] using prod_primeFactors_of_squarefree hc.squarefree |>.symm
  · obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.mp h
    have pp : p.Prime := prime_of_mem_primeFactors (by rw [hpq]; simp)
    have pq : q.Prime := prime_of_mem_primeFactors (by rw [hpq]; simp)
    replace hpq := hpq ▸ prod_primeFactors_of_squarefree hc.squarefree |>.symm
    rw [Finset.prod_insert (Finset.notMem_singleton.mpr hne), Finset.prod_singleton] at hpq
    wlog hlt : p < q
    · apply this hc hnp h (by decide) q p hne.symm pq pp (by rwa [mul_comm] at hpq)
      exact lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦
        squarefree_iff_prime_squarefree.mp hc.squarefree p pp <|
          by nth_rw 2 [← heq]; rw [hpq]
    have hdvd : q - 1 ∣ n - 1 :=
      have : Fact q.Prime := ⟨pq⟩
      hc.sub_one_dvd_sub_one (hpq ▸ dvd_mul_left q p)
    have : p * q - 1 = (p - 1) * q + (q - 1) := by
      have : q ≤ p * q := Nat.le_mul_of_pos_left q pp.pos
      rw [tsub_mul]
      omega
    rw [hpq, this, Nat.dvd_add_self_right] at hdvd
    have cop : (q - 1).Coprime q := (coprime_self_sub_left pq.pos).mpr (coprime_one_left q)
    have := succ_le_succ (le_of_dvd (lt_pred_of_succ_lt pp.one_lt) (cop.dvd_of_dvd_mul_right hdvd))
    rw [succ_pred pp.ne_zero, q.sub_one, succ_pred pq.ne_zero] at this
    exact this.not_gt hlt

theorem not_isPrimePow [Fact (1 < n)] (hc : Carmichael n) (hnp : ¬n.Prime) :
    ¬IsPrimePow n := by
  rintro ⟨p, k, pp, hk, rfl⟩
  have h := hc.card_primeFactors hnp
  simp [primeFactors_prime_pow hk.ne' pp.nat_prime] at h

end Carmichael

end FPP

/-! ### Ported helper file: MillerRabin/StrongProbable.lean -/

/-!
# Strong Probable Primes

References:
- [conrad2011miller]. We largely follow Section 5 of this paper, but we have some modifications.
-/

open Nat

/--
Let `n : ℕ` and let `n - 1 = 2 ^ s' * d` where `d` is odd.
`n` is a *strong probable prime* to base `a`, if `a ^ d = 1` or `∃ s < s', a ^ (2 ^ s * d) = -1`.
We also say `a` is a *nonwitness* to the primality of `n`.

This is Def. 2.3 of [conrad2011miller].
-/
def SPP (n : ℕ) (a : ZMod n) : Prop :=
  a ^ oddPart (n - 1) = 1 ∨
  ∃ s < val₂ (n - 1), a ^ (2 ^ s * oddPart (n - 1)) = -1

namespace SPP

section Algorithm

/-! ### Decidability of strong probable primality -/

/-!
Informally, let the *Miller–Rabin sequence* for `n` generated by `a` be:
$$ (a^d, a^{2d}, a^{4d}, \dots, a^{2^{s-1}d}, \ldots) $$
modulo `n` where `n - 1 = 2 ^ s * d` and `d` is odd. Then `n` is SPP to base `a` if and only if
the sequence starts with `1` or contains a `-1`.

This can be easily decided by an algorithm that computes the following (pseudo)code:
```lean
do
  let mut b := a ^ d
  if b = 1 then return true
  for _ in List.range s do
    if b = -1 then return true
    b := b * b
  return false
```
-/

/-- The inner loop of the single-pass Miller–Rabin algorithm. -/
def millerRabinAux (n s : ℕ) (b : ZMod n) : Bool := Id.run do
  let mut b := b
  for _ in List.range s do
    if b == -1 then return true
    b := b * b
  return false

lemma _root_.List.range_succ_eq_cons_map_succ (s : ℕ) :
    List.range (s + 1) = 0 :: (List.range s).map Nat.succ := by
  induction s with
  | zero => simp
  | succ s ih =>
    conv_lhs => rw [List.range_succ]
    conv_rhs => rw [List.range_succ]
    simp [ih]

lemma millerRabinAux_eq_true_iff {n : ℕ} (s : ℕ) (b : ZMod n) :
    millerRabinAux n s b = true ↔ ∃ s' : ℕ, s' < s ∧ b ^ 2 ^ s' = -1 := by
  unfold millerRabinAux
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ_eq_cons_map_succ]
    by_cases h : b = -1
    · constructor
      · intro _
        refine ⟨0, by omega, ?_⟩
        simp [h]
      · intro _
        simp [h]
    · suffices (∃ s' < s, (b * b) ^ 2 ^ s' = -1) ↔ ∃ s' < s + 1, b ^ 2 ^ s' = -1 by
        simpa [h] using (ih (b * b)).trans this
      constructor
      · intro ⟨s', hs', hs''⟩
        use s' + 1, by omega, by simpa [_root_.pow_succ', pow_mul, pow_two] using hs''
      · intro ⟨s', hs', hs''⟩
        have : s' ≠ 0 := by rintro rfl; apply h; simpa using hs''
        rw [show s' = s' - 1 + 1 by omega] at hs''
        use s' - 1, by omega, by simpa [_root_.pow_succ', pow_mul, pow_two] using hs''

/-- The single-pass *Miller–Rabin algorithm* that decides `SPP` in $O(\log^3 n)$. -/
def millerRabin (n : ℕ) (a : ZMod n) : Bool := Id.run do
  let s := val₂ (n - 1)
  let k := (n - 1) / 2 ^ s
  let b := a ^ k
  return b == 1 || millerRabinAux n s b

/-- `millerRabin` decides `SPP`. -/
lemma millerRabin_eq_true_iff {n : ℕ} (a : ZMod n) :
    millerRabin n a = true ↔ SPP n a := by
  simp [millerRabin, millerRabinAux_eq_true_iff, SPP, pow_mul, pow_right_comm]

end Algorithm

@[simp]
theorem not_spp_zero (n : ℕ) [Fact (1 < n)] : ¬SPP n 0 := by
  simp [SPP, pow_mul, zero_pow (oddPart_pos (n := n - 1)).ne']

section Decidable

/-- The algorithm `millerRabin` that decides `SPP` in $O(\log^3 n)$ as an instance. -/
instance decidable {n : ℕ} {a : ZMod n} :
    Decidable (SPP n a) :=
  propext (millerRabin_eq_true_iff a) ▸ decEq _ _

end Decidable

section FPP

/-- `n` is SPP to base `a` if `n` is FPP to base `a` and the square roots of 1 are ±1. -/
theorem of_fpp_of_mul_self_eq_one {n : ℕ} {a : ZMod n}
    (hf : FPP n a) (h : ∀ x : ZMod n, x * x = 1 → x = 1 ∨ x = -1) :
    SPP n a := by
  rw [SPP]
  rw [FPP, ← two_pow_val₂_mul_oddPart (n - 1)] at hf
  generalize oddPart (n - 1) = d, val₂ (n - 1) = s at *
  induction s with
  | zero =>
    left; rwa [Nat.pow_zero, one_mul] at hf
  | succ s ih =>
    rw [Nat.pow_succ, mul_right_comm, pow_mul, pow_two] at hf
    rcases h _ hf with h | h
    · rcases ih h with _ | ⟨s', hs', hs''⟩
      · left; assumption
      · right; exact ⟨s', by omega, hs''⟩
    · right; exact ⟨s, by omega, h⟩

/-- A prime is a strong probable prime to any nonzero base. -/
theorem of_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    SPP p a :=
  of_fpp_of_mul_self_eq_one (FPP.of_prime ha) (fun _ ↦ mul_self_eq_one_iff.mp)

/-- Strong probable primes are Fermat probable primes. -/
theorem fpp {n : ℕ} {a : ZMod n} (h : SPP n a) :
    FPP n a := by
  rw [FPP, ← two_pow_val₂_mul_oddPart (n - 1)]
  rcases h with h | ⟨s, hs, h⟩
  · rw [mul_comm, pow_mul, h, one_pow]
  · rw [← Nat.sub_add_cancel hs.le, pow_add, mul_rotate, pow_mul, h,
      ← succ_pred (sub_ne_zero_of_lt hs), Nat.pow_succ, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem orderOf_dvd_sub_one {n : ℕ} {a : ZMod n} (h : SPP n a) :
    orderOf a ∣ n - 1 :=
  h.fpp.orderOf_dvd_sub_one

theorem isUnit {n : ℕ} [Fact (1 < n)] {a : ZMod n} (h : SPP n a) :
    IsUnit a :=
  h.fpp.isUnit

end FPP

section NonwitnessGroup

open Subgroup

/-- The subgroup of `(ZMod n)ˣ` generated by all bases `a` such that `SPP n a`. -/
def nonwitnessGroup (n : ℕ) : Subgroup (ZMod n)ˣ :=
  closure { a | SPP n a }

variable {n : ℕ}

theorem mem_nonwitnessGroup {a : (ZMod n)ˣ} (h : SPP n a) :
    a ∈ nonwitnessGroup n :=
  subset_closure h

lemma nonwitnessGroup_le (K : Subgroup (ZMod n)ˣ) (h : ∀ a : (ZMod n)ˣ, SPP n a → a ∈ K) :
    nonwitnessGroup n ≤ K :=
  (closure_le K).mpr h

lemma spp_unit_iff {a : (ZMod n)ˣ} :
    SPP n a ↔ a ^ oddPart (n - 1) = 1 ∨
      ∃ s : ℕ, s < val₂ (n - 1) ∧ a ^ (2 ^ s * oddPart (n - 1)) = -1 := by
  simp [SPP, Units.ext_iff]

section OfPrimePow

theorem of_prime_pow_of_fpp {p m : ℕ} {a : ZMod (p ^ m)} [pp : Fact p.Prime]
    (hm : 0 < m) (hp : 2 < p) (ha : FPP (p ^ m) a) :
    SPP (p ^ m) a := by
  have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow hm.ne' pp.out.one_lt⟩
  apply of_fpp_of_mul_self_eq_one ha
  intro x h
  replace h : (x + 1) * (x - 1) = 0 := by linear_combination h
  -- ℤ-ify everything
  rw [← ZMod.natCast_zmod_val x,
    show (x.val : ZMod (p ^ m)) = ((x.val : ℤ) : ZMod (p ^ m)) by norm_cast] at *
  generalize (x.val : ℤ) = y at *
  suffices (p ^ m : ℤ) ∣ y + 1 ∨ (p ^ m : ℤ) ∣ y - 1 by
    obtain (h | h) := this
    · right
      have : (y : ZMod (p ^ m)) + 1 = 0 :=
        mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mod_cast h)
      linear_combination this
    · left
      exact_mod_cast ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (mod_cast h)).symm
  replace h : (p ^ m : ℤ) ∣ (y + 1) * (y - 1) :=
    mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (mod_cast h)
  replace pp : Prime (p : ℤ) := prime_iff_prime_int.mp pp.out
  -- p cannot divide both y + 1 and y - 1, and the result follows
  obtain (hnd | hnd) : ¬(p : ℤ) ∣ y + 1 ∨ ¬(p : ℤ) ∣ y - 1 := by
    by_contra! h
    suffices (p : ℤ) ∣ 2 by norm_cast at this; linarith [le_of_dvd (by positivity) this]
    convert (p : ℤ).dvd_sub h.1 h.2
    ring
  · right; exact pp.pow_dvd_of_dvd_mul_left m hnd h
  · left; exact pp.pow_dvd_of_dvd_mul_right m hnd h

/-!
We show that the group `nonwitnessGroup (p ^ m)` is just `(powMonoidHom (p - 1)).ker`,
and has cardinality `p - 1`, for odd primes `p`.
-/

variable {m p : ℕ} [pp : Fact p.Prime]

theorem nonwitnessGroup_of_prime_pow (hm : 0 < m) (hp : 2 < p) :
    nonwitnessGroup (p ^ m) = (powMonoidHom (p - 1)).ker := by
  have ⟨k, hk⟩ : p - 1 ∣ p ^ m - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow p 1 m
  apply le_antisymm
  · apply nonwitnessGroup_le
    intro a ha
    have : Nat.gcd (φ (p ^ m)) (p ^ m - 1) = p - 1 := by
      rw [totient_prime_pow pp.out hm, Nat.gcd_comm, Coprime.gcd_mul _ <| .pow_left _ <|
        (coprime_self_sub_right (one_le_two.trans pp.out.two_le)).mpr <| coprime_one_right _,
        Coprime.gcd_eq_one <| .pow_right _ <| (coprime_pow_right_iff hm _ _).mp <|
        (coprime_self_sub_left (one_le_pow _ _ pp.out.pos)).mpr <| coprime_one_left _, one_mul,
        gcd_eq_right ⟨k, hk⟩]
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one, ← this]
    apply Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient a))
    rw [← orderOf_units]
    exact orderOf_dvd_sub_one ha
  · intro a ha
    rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff] at ha
    push_cast at ha
    exact mem_nonwitnessGroup (of_prime_pow_of_fpp hm hp (by rw [FPP, hk, pow_mul, ha, one_pow]))

/-
Below is really just an application of Hensel's lemma, but we don't have a form of Hensel in
mathlib that can be easily converted to this. Instead we use an elementary proof as in
[conrad2011miller].
-/

private noncomputable abbrev rem (y : ZMod (p ^ (m + 1))) :
    { r : ZMod (p ^ (m + 1)) //
      y = ((y.cast : ZMod (p ^ m)).cast : ZMod (p ^ (m + 1))) + (p : ZMod (p ^ (m + 1))) ^ m * r } := by
  have := ZMod.natCast_val (R := ZMod (p ^ m)) y
  choose r hr using (ZMod.natCast_eq_iff _ _ _).mp this
  apply_fun Nat.cast (R := ZMod (p ^ (m + 1))) at hr
  rw [ZMod.natCast_zmod_val, cast_add, ← ZMod.cast_eq_val, cast_mul, cast_pow] at hr
  exact ⟨(r : ZMod (p ^ (m + 1))), hr⟩

private lemma cast_cast_pow {x : (ZMod (p ^ m))} :
    ((x.cast : ZMod (p ^ (m + 1))).cast : ZMod (p ^ m)) = x :=
  ZMod.cast_cast_zmod_of_le (Nat.pow_lt_pow_right pp.out.one_lt m.lt_succ_self).le _

private lemma lift_unique (hm : 0 < m) (x : (ZMod (p ^ m))ˣ) (hx : x ^ (p - 1) = 1) (y : (ZMod (p ^ (m + 1)))) :
    (y.cast : ZMod (p ^ m)) = x ∧ y ^ (p - 1) = 1 ↔
      y = (x.val.cast : ZMod (p ^ (m + 1))) - p ^ m * rem ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 1)) *
        ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 2))⁻¹ * (p - 1 : ZMod (p ^ (m + 1)))⁻¹ := by
  have : Fact (1 < p ^ m) := ⟨one_lt_pow hm.ne' pp.out.one_lt⟩
  have := (rem ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 1))).2
  nth_rw 1 [← ZMod.castHom_apply (h := pow_dvd_pow p m.lt_succ_self.le)] at this
  rw [RingHom.map_pow, ZMod.castHom_apply, cast_cast_pow, ← sub_eq_iff_eq_add'] at this
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at hx
  rw [← this, hx, ZMod.cast_eq_val 1, ZMod.val_one, cast_one]
  have cancel :
      ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 2)) * (p - 1) * ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 2))⁻¹ *
        ((p : ZMod (p ^ (m + 1))) - 1)⁻¹ = 1 := by
    rw [mul_right_comm (_ ^ _), ZMod.mul_inv_of_unit, one_mul, ZMod.mul_inv_of_unit]
    · have : (p - 1).Coprime (p ^ (m + 1)) := by
        apply Coprime.pow_right
        rw [coprime_self_sub_left pp.out.pos]
        exact coprime_one_left p
      simpa only [ZMod.coe_unitOfCoprime, cast_sub pp.out.pos, cast_one] using
        (ZMod.unitOfCoprime _ this).isUnit
    · by_cases hp : p = 2
      · simp only [hp, Nat.sub_self, _root_.pow_zero, isUnit_one]
      rw [isUnit_pow_iff (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne pp.out.two_le (Ne.symm hp)))]
      have : x.val.val.Coprime (p ^ (m + 1)) := by
        apply Coprime.pow_right
        rw [← coprime_pow_right_iff hm]
        exact ZMod.val_coe_unit_coprime x
      simpa only [ZMod.coe_unitOfCoprime, ZMod.natCast_val] using
        (ZMod.unitOfCoprime _ this).isUnit
  have hrem := (rem (y : ZMod (p ^ (m + 1)))).2
  constructor
  · intro ⟨h₁, h₂⟩
    nth_rw 1 [h₁] at hrem
    rw [hrem, mul_comm, ZMod.add_mul_prime_pow_pow _ _ hm (zero_lt_sub_of_lt pp.out.one_lt), Nat.sub_sub,
      cast_sub pp.out.pos, cast_one, ← eq_sub_iff_add_eq'] at h₂
    rw [hrem, sub_eq_add_neg, add_left_cancel_iff, ← neg_mul, ← neg_mul, neg_sub, ← h₂,
      ← one_mul (_ * _)]
    nth_rw 1 [← cancel]
    ring
  · intro h
    have h₁ := congr((ZMod.castHom (pow_dvd_pow p m.lt_succ_self.le) (ZMod (p ^ m))) $h)
    rw [ZMod.castHom_apply, map_sub, map_mul, map_mul, map_sub, ZMod.castHom_apply, map_pow,
      ZMod.castHom_apply, map_one, ZMod.castHom_apply, cast_cast_pow, hx, sub_self, zero_mul,
      zero_mul, sub_zero] at h₁
    use h₁
    nth_rw 1 [h₁] at hrem
    rw [hrem, sub_eq_add_neg, add_left_cancel_iff, ← neg_mul, ← neg_mul, neg_sub] at h
    rw [hrem, mul_comm, ZMod.add_mul_prime_pow_pow _ _ hm (zero_lt_sub_of_lt pp.out.one_lt), Nat.sub_sub,
      cast_sub pp.out.pos, cast_one, mul_assoc (_ ^ _), mul_comm _ (_ ^ _), h,
      ← eq_sub_iff_add_eq', ← one_mul (1 - _)]
    nth_rw 5 [← cancel]
    ring

private lemma card_ker_powMonoidHom_sub_one_of_prime_pow (hm : 0 < m) :
    Nat.card ((powMonoidHom (p - 1)).ker : Subgroup (ZMod (p ^ m))ˣ) = p - 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    calc
      _ = Nat.card (ZMod (p ^ 1))ˣ := by
        rw [card_eq_iff_eq_top, eq_top_iff', pow_one]
        intro x
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ZMod.units_pow_card_sub_one_eq_one]
      _ = p - 1 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, pow_one, totient_prime pp.out]
  | succ m hm ih =>
    conv_rhs => rw [← ih]
    simp_rw [MonoidHom.mem_ker, powMonoidHom_apply]
    refine Nat.card_congr ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨x, hx⟩
      use ZMod.unitsMap (pow_dvd_pow p m.lt_succ_self.le) x
      rw [← MonoidHom.map_pow, hx, MonoidHom.map_one]
    · intro ⟨x, hx⟩
      let y := (x.val.cast : ZMod (p ^ (m + 1))) - p ^ m * rem ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 1)) *
        ((x.val.cast : ZMod (p ^ (m + 1))) ^ (p - 2))⁻¹ * (p - 1 : ZMod (p ^ (m + 1)))⁻¹
      use Units.ofPowEqOne y (p - 1) ((lift_unique hm x hx y).mpr rfl).2 (sub_ne_zero_of_lt pp.out.one_lt)
      exact Units.pow_ofPowEqOne _ _
    · intro ⟨y, hy⟩
      rw [Subtype.mk.injEq, Units.ext_iff]
      let x := ZMod.unitsMap (pow_dvd_pow p m.lt_succ_self.le) y
      refine ((lift_unique hm x ?_ _).mp ⟨rfl, ?_⟩).symm
      · simpa using congr(ZMod.unitsMap (pow_dvd_pow p m.lt_succ_self.le) $hy)
      · simpa [Units.ext_iff] using hy
    · intro ⟨x, hx⟩
      simpa [Units.ext_iff, ZMod.unitsMap_def] using ((lift_unique hm x hx _).mpr rfl).1

theorem card_nonwitnessGroup_of_prime_pow (hm : 0 < m) (hp : 2 < p) :
    Nat.card (nonwitnessGroup (p ^ m)) = p - 1 := by
  rw [← card_ker_powMonoidHom_sub_one_of_prime_pow hm, nonwitnessGroup_of_prime_pow hm hp]

end OfPrimePow

section DefS₀G

/-- This is `i₀` in Sec. 5 of [conrad2011miller]. -/
def s₀ (n : ℕ) : ℕ :=
  Nat.findGreatest (fun s ↦ ∃ a : (ZMod n)ˣ, a ^ (2 ^ s * oddPart (n - 1)) = -1) (val₂ (n - 1) - 1)

lemma s₀_lt_val₂ [Fact (1 < n)] (ho : Odd n) : s₀ n < val₂ (n - 1) := by
  exact lt_of_le_pred (val₂_of_even (Nat.Odd.sub_odd ho ⟨0, rfl⟩)) (findGreatest_le (val₂ (n - 1) - 1))

lemma s₀_spec (n) [Fact (1 < n)] : ∃ a : (ZMod n)ˣ, a ^ (2 ^ s₀ n * oddPart (n - 1)) = -1 :=
  findGreatest_spec (P := fun s ↦ ∃ a, a ^ (2 ^ s * oddPart (n - 1)) = -1) (Nat.zero_le _) <| by
    use -1
    simp [odd_oddPart.neg_one_pow]

lemma le_s₀ {s : ℕ} {a : (ZMod n)ˣ} (hs : s < val₂ (n - 1))
    (ha : a ^ (2 ^ s * oddPart (n - 1)) = -1) : s ≤ s₀ n :=
  le_findGreatest (le_pred_of_lt hs) ⟨a, ha⟩

abbrev G (n : ℕ) : Subgroup (ZMod n)ˣ :=
  comap (powMonoidHom (2 ^ s₀ n * oddPart (n - 1))) (closure {-1})

theorem nonwitnessGroup_le_G :
    nonwitnessGroup n ≤ G n := by
  apply nonwitnessGroup_le
  intro a ha
  rw [G, mem_comap, powMonoidHom_apply]
  rcases spp_unit_iff.mp ha with ha | ⟨s, hs, ha⟩
  · rw [mul_comm, pow_mul]
    simp [ha]
  · rw [← Nat.add_sub_cancel' (le_s₀ hs ha), pow_add, mul_right_comm, pow_mul, ha,
      mem_closure_singleton]
    use 2 ^ (s₀ n - s)
    norm_cast

end DefS₀G

section OfNotCarmichael

/-- An equivalent of nonwitnessGroup but for Fermat probable primes. -/
abbrev F (n : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom (n - 1)).ker

theorem G_lt_F_of_not_isPrimePow [hn : Fact (1 < n)] (ho : Odd n) (hnp : ¬IsPrimePow n) :
    G n < F n := by
  apply lt_of_le_of_ne
  · intro a
    rw [G, mem_comap, powMonoidHom_apply, F, MonoidHom.mem_ker, powMonoidHom_apply,
      mem_closure_neg_one]
    intro ha
    rw [← two_pow_val₂_mul_oddPart (n - 1), ← Nat.sub_add_cancel (s₀_lt_val₂ ho), pow_add,
      mul_assoc, mul_comm, pow_mul, Nat.pow_succ, mul_right_comm, pow_mul]
    rcases ha with ha | ha <;> rw [ha]
    · rw [one_pow, one_pow]
    · rw [neg_one_sq, one_pow]
  · let ⟨p, s, k, _, _, hpsk, cop, hk, hps⟩ :=
      exists_pow_prime_dvd_and_coprime_of_odd hn.out ho hnp
    let ⟨a₀, ha₀⟩ := s₀_spec n
    let a := (ZMod.chineseRemainderₓ cop).symm (ZMod.unitsMap ⟨k, hpsk⟩ a₀, 1)
    let a' := ZMod.unitsMap (dvd_of_eq hpsk) a
    have aF : a' ∈ F n := by
      suffices a ^ (n - 1) = 1 by
        simpa [a'] using congr(ZMod.unitsMap _ $this)
      suffices a₀ ^ (n - 1) = 1 by
        rw [← map_pow, Prod.pow_mk, one_pow, ← map_pow, this, map_one, ← Prod.one_eq_mk, map_one]
      rw [← two_pow_val₂_mul_oddPart (n - 1), ← Nat.sub_add_cancel (s₀_lt_val₂ ho), pow_add,
        mul_assoc, mul_comm, pow_mul, Nat.pow_succ, mul_right_comm, pow_mul, ha₀]
      simp
    intro hGF
    rw [← hGF, G, mem_comap, powMonoidHom_apply, mem_closure_neg_one] at aF
    rcases aF with h | h <;>
      apply_fun ZMod.unitsMap (dvd_of_eq hpsk.symm) at h <;>
      rw [map_pow, ← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self,
        MonoidHom.id_apply] at h
    · apply @ZMod.neg_one_ne_one (p ^ s) ⟨hps⟩
      apply_fun ZMod.unitsMap ⟨k, hpsk⟩ at ha₀
      rw [map_pow, ZMod.unitsMap_neg, map_one] at ha₀
      simpa +zetaDelta [ha₀] using congr(ZMod.unitsMap ⟨k, rfl⟩ $h |>.val)
    · apply @ZMod.neg_one_ne_one k ⟨hk⟩
      simpa +zetaDelta using congr(ZMod.unitsMap ⟨p ^ s, mul_comm _ _⟩ $h |>.val).symm

theorem F_lt_top_of_not_carmichael (hc : ¬FPP.Carmichael n): F n < ⊤ := by
  rw [lt_top_iff_ne_top]
  contrapose! hc
  intro a
  simpa [FPP.fpp_unit_iff] using (Subgroup.eq_top_iff' _).mp hc a

end OfNotCarmichael

section OfCarmichael

/-! We adapt the proof from [conrad2011miller], to a more inductive argument rather than to work with lists of
primes. `H m` is here a subgroup of `(ZMod n)ˣ`, similar to H in [conrad2011miller] but `m`-indexed. -/

abbrev H {m n : ℕ} (h : m ∣ n) : Subgroup (ZMod n)ˣ :=
  comap (powMonoidHom (2 ^ s₀ n * oddPart (n - 1))) (comap (ZMod.unitsMap h) (closure {-1}))

/-! We show, for n = m₁m₂m₃ where m₁, m₂, m₃ pairwise coprime (in particular when n Carmichael):
  H(m₁m₂) ⊓ H(m₃) < H(m₁) ⊓ H(m₂) ⊓ H(m₃)
using CRT⁻¹ (a₀ : ℤ/m₁, 1 : ℤ/m₂m₃) in H(m₁) and H(m₂m₃) ≤ H(m₁) ⊓ H(m₂), but not in H(m₁m₂)

Then for pairwise coprime m₁, m₂, m₃:
    G(m₁m₂m₃) = H(m₁m₂m₃) < H(m₁m₂) ⊓ H(m₃) < H(m₁) ⊓ H(m₂) ⊓ H(m₃)
since
· lemma on m₁ := m₁m₂, m₂ := m₃, m₃ := 1 (note H(1) = ⊤)
· lemma on m₁ := m₁, m₂ := m₂, m₃ := m₃
So |G| ≤ 1/4 * φ(n).

With this lemma, I think this generalizes beyond 3 without much difficulty:
  |G| ≤ 2ʳ⁻¹ φ(n) where r = n.primeFactors.length
but is not needed for the 1/4 bound so not proven. -/

theorem G_eq_H : G n = H (dvd_refl n) := by
  simp [H]

lemma H_one : H (one_dvd n) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  simp only [H, mem_comap, mem_comap, mem_closure_neg_one, powMonoidHom_apply]
  exact Or.inl (Subsingleton.eq_one _)

lemma H_le_H_of_dvd {m₁ m₂ : ℕ} (h₁ : m₁ ∣ m₂) (h₂ : m₂ ∣ n) :
    H h₂ ≤ H (h₁.trans h₂) := by
  unfold H
  rw [← ZMod.unitsMap_comp h₁ h₂, ← comap_comap]
  apply comap_mono
  apply comap_mono
  intro a ha
  rw [mem_comap]
  rw [mem_closure_neg_one] at ha ⊢
  rcases ha with ha | ha <;> simp [ha]

lemma H_mul_le_H_inf_H {m₁ m₂ : ℕ} (h : m₁ * m₂ ∣ n) :
    H h ≤ H (dvd_of_mul_right_dvd h) ⊓ H (dvd_of_mul_left_dvd h) :=
  le_inf (H_le_H_of_dvd (dvd_mul_right m₁ m₂) h) (H_le_H_of_dvd (dvd_mul_left m₂ m₁) h)

/-- The lemma mentioned above.
Only used for h := dvd_of_eq _, but this very convenient for type casting. -/
theorem H_inf_H_lt_H_inf_H_inf_H [NeZero n] {m₁ m₂ m₃ : ℕ}
    (h₁ : 2 < m₁) (h₂ : 2 < m₂) (hc : m₁.Coprime (m₂ * m₃)) (h₁₂₃n : m₁ * m₂ * m₃ ∣ n) :
    H (dvd_of_mul_right_dvd h₁₂₃n) ⊓ H (dvd_of_mul_left_dvd h₁₂₃n) <
      H (dvd_of_mul_right_dvd (dvd_of_mul_right_dvd h₁₂₃n)) ⊓
      H (dvd_of_mul_left_dvd (dvd_of_mul_right_dvd h₁₂₃n)) ⊓ H (dvd_of_mul_left_dvd h₁₂₃n) := by
  have h₁₂n := dvd_of_mul_right_dvd h₁₂₃n
  have h₁n := dvd_of_mul_right_dvd h₁₂n
  have h₂n := dvd_of_mul_left_dvd h₁₂n
  have h₃n := dvd_of_mul_left_dvd h₁₂₃n
  have h₁₂₃'n := mul_assoc m₁ m₂ m₃ ▸ h₁₂₃n
  have hn : Fact (1 < n) := ⟨h₁.le.trans (le_of_dvd (pos_iff_ne_zero.mpr NeZero.out) h₁n)⟩
  apply lt_of_le_of_ne (inf_le_inf_right _ (H_mul_le_H_inf_H h₁₂n))
  intro hH
  let ⟨a₀, ha₀⟩ := s₀_spec n
  let a := (ZMod.chineseRemainderₓ hc).symm (ZMod.unitsMap h₁n a₀, 1)
  let ⟨b, hb⟩ := ZMod.unitsMap_surjective h₁₂₃'n a
  have : b ∈ H h₁₂n := by
    suffices b ∈ H h₁n ⊓ H h₂n ⊓ H h₃n by rw [← hH] at this; exact (mem_inf.mp this).1
    rw [inf_assoc, mem_inf]
    apply And.imp_right fun h ↦ H_mul_le_H_inf_H (dvd_of_mul_left_dvd h₁₂₃'n) h
    constructor <;> rw [H, mem_comap, mem_comap, powMonoidHom_apply, mem_closure_neg_one]
    · right
      rw [← ZMod.unitsMap_comp (dvd_mul_right m₁ (m₂ * m₃)) h₁₂₃'n, map_pow, MonoidHom.comp_apply,
        hb, ZMod.unitsMap_chineseRemainderₓ_symm, ← map_pow, ha₀, ZMod.unitsMap_neg, map_one]
    · left
      rw [← ZMod.unitsMap_comp (dvd_mul_left (m₂ * m₃) m₁) h₁₂₃'n, map_pow, MonoidHom.comp_apply,
        hb, ZMod.unitsMap_chineseRemainderₓ_symm', one_pow]
  rw [H, mem_comap, mem_comap, powMonoidHom_apply,
    ← ZMod.unitsMap_comp (mul_assoc m₁ m₂ m₃ ▸ dvd_mul_right (m₁ * m₂) m₃) h₁₂₃'n,
    MonoidHom.comp_apply, map_pow, hb, ← map_pow, Prod.pow_mk, one_pow, ← map_pow, ha₀,
    ZMod.unitsMap_neg, map_one, mem_closure_neg_one] at this
  rcases this with h | h
  · apply_fun (ZMod.unitsMap (dvd_mul_right m₁ m₂) · |>.val) at h
    apply @ZMod.neg_one_ne_one m₁ ⟨h₁⟩
    simpa [← MonoidHom.comp_apply, ZMod.unitsMap_comp] using h
  · apply_fun (ZMod.unitsMap (dvd_mul_left m₂ m₁) · |>.val) at h
    apply @ZMod.neg_one_ne_one m₂ ⟨h₂⟩
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      ← ZMod.unitsMap_comp (dvd_mul_right m₂ m₃) (dvd_mul_left (m₂ * m₃) m₁)] at h
    simpa using h.symm

theorem H_lt_H_inf_H {m₁ m₂ : ℕ} [NeZero n] (h₁ : 2 < m₁) (h₂ : 2 < m₂)
    (hc : m₁.Coprime m₂) (h : m₁ * m₂ ∣ n) :
    H h < H (dvd_of_mul_right_dvd h) ⊓ H (dvd_of_mul_left_dvd h) := by
  rw [← inf_top_eq (a := H h), ← inf_top_eq (a := H _ ⊓ H _), ← H_one]
  apply H_inf_H_lt_H_inf_H_inf_H h₁ h₂ <;> rwa [mul_one]

-- Carmichael numbers are of the form of the lemma
theorem eq_mul_mul_of_carmichael [hn : Fact (1 < n)] (hc : FPP.Carmichael n) (hnp : ¬n.Prime) :
    ∃ m₁ m₂ m₃, n = m₁ * m₂ * m₃ ∧ m₁.Coprime m₂ ∧ m₁.Coprime m₃ ∧ m₂.Coprime m₃ ∧
      2 < m₁ ∧ 2 < m₂ ∧ 2 < m₃ := by
    have h := hc.card_primeFactors hnp
    rcases (show 2 ≤ n from hn.out).eq_or_lt with rfl | hn2
    · simp [Nat.prime_two] at hnp
    have ho := hc.odd hn2
    obtain ⟨p, s, k, pp, spos, rfl, pcop, hk, hps⟩ :=
      exists_pow_prime_dvd_and_coprime_of_odd hn.out ho (hc.not_isPrimePow hnp)
    obtain rfl : s = 1 := by
      by_contra hs
      apply pow_two p ▸ squarefree_iff_prime_squarefree.mp hc.squarefree p pp
      use p ^ (s - 2) * k
      rw [← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' (lt_of_le_of_ne spos.nat_succ_le (Ne.symm hs))]
    rw [p.pow_one] at *
    obtain ⟨q, t, l, _, _, rfl, qcop, hl, hqt⟩ :=
      exists_pow_prime_dvd_and_coprime_of_odd hk.le (ho.of_dvd_nat ⟨p, mul_comm _ _⟩) <| by
        rintro ⟨q, t, pq, _, rfl⟩
        rw [primeFactors_mul (by positivity) (by positivity), pp.primeFactors,
          primeFactors_prime_pow (by positivity) pq.nat_prime, Finset.card_union,
          Finset.card_singleton, Finset.card_singleton] at h
        omega
    use p, q ^ t, l, (mul_assoc _ _ _).symm
    use pcop.coprime_mul_right_right, pcop.coprime_mul_left_right

end OfCarmichael

/-- By combining the cases for Carmichael and non-Carmichael, we get the following lemma,
from which the Miller–Rabin property follows easily. -/
theorem nonwitnessGroup_lt_lt_of_not_isPrimePow [Fact (1 < n)] (ho : Odd n) (hnpp : ¬IsPrimePow n) :
    ∃ K : Subgroup (ZMod n)ˣ, nonwitnessGroup n < K ∧ K < ⊤ := by
  have hnp : ¬n.Prime := fun np ↦ hnpp np.isPrimePow
  by_cases hc : FPP.Carmichael n
  · rcases eq_mul_mul_of_carmichael hc hnp with ⟨m₁, m₂, m₃, hn, h₁₂, h₁₃, h₂₃, h₁, h₂, h₃⟩
    use H ((dvd_mul_right (m₁ * m₂) m₃).trans (dvd_of_eq hn.symm)) ⊓
      H ((dvd_mul_left m₃ (m₁ * m₂)).trans (dvd_of_eq hn.symm))
    constructor
    · calc
        _ ≤ G n := nonwitnessGroup_le_G
        _ = H (dvd_refl n) := G_eq_H
        _ = H (dvd_of_eq hn.symm) := le_antisymm (H_le_H_of_dvd (dvd_of_eq hn.symm) (dvd_refl n))
          (H_le_H_of_dvd (dvd_of_eq hn) (dvd_of_eq hn.symm))
        _ < _ := H_lt_H_inf_H ((by decide : 2 < 2 * 2).trans (by gcongr)) h₃
          (h₁₃.mul_left h₂₃) (dvd_of_eq hn.symm)
    · calc
        _ < H _ ⊓ H _ ⊓ H _ := H_inf_H_lt_H_inf_H_inf_H h₁ h₂ (h₁₂.mul_right h₁₃) (dvd_of_eq hn.symm)
        _ ≤ ⊤ := le_top
  · use F n
    constructor
    · calc
        _ ≤ G n := nonwitnessGroup_le_G
        _ < F n := G_lt_F_of_not_isPrimePow ho hnpp
    · exact F_lt_top_of_not_carmichael hc

/--
The proportion of Miller–Rabin nonwitnesses of odd composite `n` in `(ZMod n)ˣ` is at most 1/4.
-/
theorem card_nonwitnessGroup_le_of_not_prime [Fact (1 < n)]
    (ho : Odd n) (hnp : ¬n.Prime) (h9 : n ≠ 9) :
    4 * Nat.card (nonwitnessGroup n) ≤ φ n := by
  by_cases hpp : IsPrimePow n
  · have ⟨p, m, pp, hm, h⟩ := hpp
    obtain rfl := h
    replace pp := pp.nat_prime
    have : Fact p.Prime := ⟨pp⟩
    have hp : 2 < p := lt_of_le_of_ne pp.two_le fun hp ↦ ho.not_two_dvd_nat ⟨p ^ m.pred,
      by rw [← hp, mul_comm, ← Nat.pow_succ, m.succ_pred hm.ne']⟩
    calc
    _ = 4 * (p - 1) := by rw [card_nonwitnessGroup_of_prime_pow hm hp]
    _ ≤ φ (p ^ m) := by
      rw [totient_prime_pow pp hm]
      apply Nat.mul_le_mul_right
      replace hm := lt_of_le_of_ne hm.nat_succ_le fun pm ↦ hnp (by rwa [← pm, pow_one])
      rcases hm.nat_succ_le.eq_or_lt with rfl | hm
      · rw [pow_one]
        by_contra hp
        interval_cases p
        exact h9 rfl
      apply (pow_le_pow_left' pp.two_le 2).trans
      exact pow_le_pow_right' pp.pos (le_pred_of_lt hm)
  · have ⟨K, hK₁, hK₂⟩ := nonwitnessGroup_lt_lt_of_not_isPrimePow ho hpp
    classical
    calc
      _ = 2 * (2 * Nat.card (nonwitnessGroup n)) := by rw [← mul_assoc]; rfl
      _ ≤ 2 * Nat.card K := Nat.mul_le_mul_left 2 (two_mul_card_le_card_of_lt hK₁)
      _ ≤ Nat.card (⊤ : Subgroup _) := two_mul_card_le_card_of_lt hK₂
      _ = Fintype.card (ZMod n)ˣ := card_top.trans Nat.card_eq_fintype_card
      _ = φ n := ZMod.card_units_eq_totient n

end NonwitnessGroup

open Finset

/--
The proportion of Miller–Rabin nonwitnesses of odd composite `n` in `ZMod n \ {0}` is at most 1/4.
-/
theorem card_le_of_not_prime {n : ℕ} [hn : Fact (1 < n)] [NeZero n] (ho : Odd n)
    (hnp : ¬n.Prime) :
    4 * #{a | SPP n a} ≤ n - 1 := by
  rcases eq_or_ne n 9 with rfl | h9
  · have val28 : val₂ 8 = 3 := by
      have h : padicValNat 2 (2 ^ 3) = 3 := padicValNat.prime_pow 3
      simpa [val₂] using h
    have (a : ZMod 9) : SPP 9 a ↔ a = 1 ∨ a = -1 := by
      rw [SPP, oddPart, val28]
      constructor
      · contrapose!
        intro ⟨h1, hn1⟩
        fin_cases a <;> first | contradiction | decide
      · rintro (rfl | rfl) <;> decide
    have hcard9 : (#{a | SPP 9 a} : ℕ) = 2 := by
      have hset : (Finset.univ.filter (fun a : ZMod 9 => SPP 9 a)) =
          ({1, -1} : Finset (ZMod 9)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          rcases (this a).mp h with rfl | rfl <;> simp
        · intro h
          rcases h with rfl | rfl <;> simp [this]
      show Finset.card (Finset.univ.filter (fun a : ZMod 9 => SPP 9 a)) = 2
      rw [hset]
      have hne9 : (1 : ZMod 9) ≠ (-1 : ZMod 9) := by decide
      simp [hne9]
    calc
      4 * #{a | SPP 9 a} = 4 * 2 := by rw [hcard9]
      _ ≤ 9 - 1 := by decide
  · calc
      _ = 4 * Nat.card {a // SPP n a} := by simp [Fintype.card_subtype]
      _ ≤ 4 * Nat.card (nonwitnessGroup n) := by
        gcongr
        have (x : {a // SPP n a}) : ∃ a' : nonwitnessGroup n, a'.val.val = x.val := by
          choose a' ha' using x.prop.isUnit
          use ⟨a', mem_nonwitnessGroup (ha' ▸ x.prop)⟩
        choose f hf using this
        apply Nat.card_le_card_of_injective f
        intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
        simpa [hf] using congr(($h).val.val)
      _ ≤ φ n := card_nonwitnessGroup_le_of_not_prime ho hnp h9
      _ ≤ n - 1 := le_pred_of_lt (totient_lt n hn.out)

section Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

end Probability

end SPP

/-! ## Bridge to the project statement -/

namespace LinftySVP.Layered.Proofs

namespace MillerRabin

open _root_.LinftySVP.Layered.Main.Model

/-- The project test strongBase agrees with the strong probable prime predicate SPP:
for a base a below p, strongBase p a is true exactly when a is a strong liar
modulo p. -/
theorem strongBase_iff_spp (p a : ℕ) (hap : a < p) :
    strongBase p a = true ↔ SPP p (a : ZMod p) := by
  have hval : val₂ (p - 1) = (p - 1).factorization 2 := by
    exact (Nat.factorization_def (p - 1) Nat.prime_two).symm
  have hodd : (p - 1) / 2 ^ (p - 1).factorization 2 = oddPart (p - 1) := by
    rw [oddPart, ← hval]
  unfold strongBase
  simp only [hval, hodd, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, SPP]
  constructor
  · intro h
    rcases h with h | ⟨j, hj, hj'⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [mul_comm, pow_mul]
      exact hj'
  · intro h
    rcases h with h | ⟨j, hj, hj'⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [← pow_mul, mul_comm]
      exact hj'

/-- The bases counted by the project (the elements of Fin (p-1), tested by strongBase)
correspond bijectively to the nonzero residues modulo p tested by SPP. -/
theorem card_strongBase_eq_card_spp (p : ℕ) [NeZero p] (hp : 1 < p) :
    (Finset.univ.filter (fun b : Fin (p - 1) => strongBase p (b.val + 1))).card =
      (Finset.univ.filter (fun a : ZMod p => SPP p a)).card := by
  letI : Fact (1 < p) := ⟨hp⟩
  refine Finset.card_bij
    (s := Finset.univ.filter (fun b : Fin (p - 1) => strongBase p (b.val + 1)))
    (t := Finset.univ.filter (fun a : ZMod p => SPP p a))
    (fun (b : Fin (p - 1)) _ => ((b.val + 1 : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro b hb
    have hstrong : strongBase p (b.val + 1) = true :=
      (Finset.mem_filter.mp hb).2
    have hlt : b.val + 1 < p := by
      have := b.isLt
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (strongBase_iff_spp p (b.val + 1) hlt).mp hstrong
  · intro b1 hb1 b2 hb2 h
    apply Fin.ext
    have hval1 : b1.val + 1 < p := by
      have := b1.isLt
      omega
    have hval2 : b2.val + 1 < p := by
      have := b2.isLt
      omega
    have hz : b1.val + 1 = b2.val + 1 := by
      have h' := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt hval1, ZMod.val_natCast_of_lt hval2] using h'
    omega
  · intro a ha
    have hspp : SPP p a := (Finset.mem_filter.mp ha).2
    have ha0 : a ≠ 0 := by
      intro hzero
      exact SPP.not_spp_zero p (hzero ▸ hspp)
    have hvalpos : 0 < a.val := ZMod.val_pos (a := a) |>.mpr ha0
    have hvalle : a.val ≤ p - 1 := by
      have := ZMod.val_lt a
      omega
    refine ⟨⟨a.val - 1, ?_⟩, ?_, ?_⟩
    · omega
    · have hlt : a.val - 1 + 1 < p := by omega
      have heq : ((a.val - 1 + 1 : ℕ) : ZMod p) = a := by
        have hval : (a.val - 1 + 1 : ℕ) = a.val := by omega
        rw [hval, ZMod.natCast_zmod_val]
      rw [← heq] at hspp
      have hstrong : strongBase p (a.val - 1 + 1) = true :=
        (strongBase_iff_spp p (a.val - 1 + 1) hlt).mpr hspp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrong⟩
    · have heq : ((a.val - 1 + 1 : ℕ) : ZMod p) = a := by
        have hval : (a.val - 1 + 1 : ℕ) = a.val := by omega
        rw [hval, ZMod.natCast_zmod_val]
      exact heq

/-- The project obligation field millerRabinError is proved. -/
theorem millerRabinError_holds : MillerRabinError := by
  intro p hp2 hodd hpcomp
  haveI : Fact (1 < p) := ⟨by omega⟩
  haveI : NeZero p := ⟨by omega⟩
  rw [card_strongBase_eq_card_spp p (by omega)]
  exact SPP.card_le_of_not_prime hodd hpcomp

end MillerRabin

end Proofs

end Layered

end LinftySVP
