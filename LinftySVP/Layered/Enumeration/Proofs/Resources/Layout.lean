import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSizeDegree

/-! # The explicit price layout

`coordinate = ⟨100 * 2^3078, 1536⟩` covers `stdWidth`, and
`slotPoly = ⟨9 * 55 * ((8 * 32^14)^8 * 2^752 * 10^60), 889⟩` covers the slot
requirement, whose `3^n` factor comes from `Wcap`. Both are closed natural-number
expressions, independent of any base, callback or basic price.

Large literals are never evaluated: all steps are symbolic (`pow_mul`, `mul_pow`,
monotonicity), and the big constants are generalized before `ring`. -/

set_option exponentiation.threshold 4096

noncomputable section
namespace LinftySVP.Layered.Enumeration.Resources

open Algorithm LinftySVP.Layered.Main LinftySVP.Layered.Main.Model

/-- The coordinate monomial. -/
def coordinatePoly : Polynomial := ⟨100 * 2 ^ 3078, 1536⟩

/-- The slot monomial (its `3^n` factor is supplied by `Prices.slots`). -/
def slotPolynomial : Polynomial := ⟨9 * 55 * ((8 * 32 ^ 14) ^ 8 * 2 ^ 752 * 10 ^ 60), 889⟩

/-- The layout entering program text: two closed monomials. -/
def layout : Layout := ⟨⟨100 * 2 ^ 3078, 1536⟩,
  ⟨9 * 55 * ((8 * 32 ^ 14) ^ 8 * 2 ^ 752 * 10 ^ 60), 889⟩⟩

/-! ## Coordinate width -/

theorem stdWidth_le_coordinate (a : Input) : stdWidth a ≤ coordinatePoly.atInput a := by
  have hpay := Impl.ReduceBasis.ShortPage.payload_linear_power a
  have hx_le : a.n + a.S + 2 ≤ 2 * a.X := by unfold Input.X; omega
  have hpay' : payloadBits a ≤ 2 ^ 512 * a.X ^ 256 := by
    have hmul : 2 * (2 * a.X) = 2 ^ 2 * a.X := by omega
    have h512 : 2 * 256 = 512 := by decide
    calc
      payloadBits a ≤ (2 * (a.n + a.S + 2)) ^ 256 := hpay
      _ ≤ (2 * (2 * a.X)) ^ 256 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hx_le) 256
      _ = (2 ^ 2 * a.X) ^ 256 := by rw [hmul]
      _ = (2 ^ 2) ^ 256 * a.X ^ 256 := mul_pow _ _ 256
      _ = 2 ^ 512 * a.X ^ 256 := by rw [← pow_mul, h512]
  have hbase : a.n + a.S + payloadBits a + 2 ≤ 2 ^ 513 * a.X ^ 256 := by
    have h1 : a.n + a.S + 2 ≤ 2 * a.X ^ 256 :=
      hx_le.trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) a.X))
    calc
      a.n + a.S + payloadBits a + 2 = (a.n + a.S + 2) + payloadBits a := (by omega)
      _ ≤ 2 * a.X ^ 256 + 2 ^ 512 * a.X ^ 256 := Nat.add_le_add h1 hpay'
      _ ≤ 2 ^ 512 * a.X ^ 256 + 2 ^ 512 * a.X ^ 256 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 512 ≠ 0) 2)) _
      _ = 2 * (2 ^ 512 * a.X ^ 256) := (Nat.two_mul _).symm
      _ = (2 * 2 ^ 512) * a.X ^ 256 := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ 513 * a.X ^ 256 := by rw [← pow_succ']
  have hpow6 : (a.n + a.S + payloadBits a + 2) ^ 6 ≤ 2 ^ 3078 * a.X ^ 1536 := by
    have h3078 : 513 * 6 = 3078 := by decide
    have h1536 : 256 * 6 = 1536 := by decide
    calc
      (a.n + a.S + payloadBits a + 2) ^ 6 ≤ (2 ^ 513 * a.X ^ 256) ^ 6 :=
        Nat.pow_le_pow_left hbase 6
      _ = (2 ^ 513) ^ 6 * (a.X ^ 256) ^ 6 := mul_pow _ _ 6
      _ = 2 ^ 3078 * a.X ^ 1536 := by rw [← pow_mul, ← pow_mul, h3078, h1536]
  rw [stdWidth, coordinatePoly, Polynomial.atInput]
  calc
    100 * (a.n + a.S + payloadBits a + 2) ^ 6 ≤ 100 * (2 ^ 3078 * a.X ^ 1536) :=
      Nat.mul_le_mul_left 100 hpow6
    _ = (100 * 2 ^ 3078) * a.X ^ 1536 := (Nat.mul_assoc _ _ _).symm
    _ ≤ (100 * 2 ^ 3078 + 1) * a.X ^ 1536 := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-! ## Slot count -/

theorem two_pow_h_le (n : ℕ) : 2 ^ h n ≤ 8 * 32 ^ 14 * (n + 2) ^ 94 := by
  exact_mod_cast two_pow_h_poly_bound n

theorem two_pow_eight_h_le (a : Input) :
    2 ^ (8 * h a.n) ≤ (8 * 32 ^ 14) ^ 8 * (2 ^ 752 * a.X ^ 752) := by
  have h752 : 94 * 8 = 752 := by decide
  calc
    2 ^ (8 * h a.n) = (2 ^ h a.n) ^ 8 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (8 * 32 ^ 14 * (a.n + 2) ^ 94) ^ 8 := Nat.pow_le_pow_left (two_pow_h_le a.n) 8
    _ = (8 * 32 ^ 14) ^ 8 * (a.n + 2) ^ 752 := by rw [mul_pow, ← pow_mul, h752]
    _ ≤ (8 * 32 ^ 14) ^ 8 * (2 * a.X) ^ 752 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by (unfold Input.X; omega)) 752)
    _ = (8 * 32 ^ 14) ^ 8 * (2 ^ 752 * a.X ^ 752) := by rw [mul_pow 2 a.X 752]

theorem wcap_le (a : Input) :
    Wcap a.n a.S ≤ 3 ^ a.n * (((8 * 32 ^ 14) ^ 8 * 2 ^ 752 * 10 ^ 60) * a.X ^ 880) := by
  have hW : Wcap a.n a.S = 3 ^ a.n * 2 ^ (8 * h a.n) * (10 ^ 60 * a.X ^ 128) := rfl
  rw [hW]
  have h8 := two_pow_eight_h_le a
  generalize (8 * 32 ^ 14) ^ 8 = c at h8 ⊢
  generalize 2 ^ (8 * h a.n) = t at h8 ⊢
  generalize (2 : ℕ) ^ 752 = u at h8 ⊢
  generalize (10 : ℕ) ^ 60 = v
  generalize a.X = X at h8 ⊢
  generalize (3 : ℕ) ^ a.n = e
  calc
    e * t * (v * X ^ 128) ≤ e * (c * (u * X ^ 752)) * (v * X ^ 128) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8)
    _ = e * ((c * u * v) * X ^ 880) := by ring

theorem slot_requirement_le (a : Input) :
    2 + (a.n + 1 + 2 * (a.n + 2) ^ 2) * basicCredit a ≤
      2 + 3 ^ a.n * slotPolynomial.atInput a := by
  apply Nat.add_le_add_left
  have hA : a.n + 1 + 2 * (a.n + 2) ^ 2 ≤ 9 * a.X ^ 2 := by
    have h1 : a.n + 1 ≤ a.X := by unfold Input.X; omega
    have h3 : (a.n + 2) ^ 2 ≤ (2 * a.X) ^ 2 := Nat.pow_le_pow_left (by (unfold Input.X; omega)) 2
    have h4 : a.X ≤ a.X ^ 2 := Nat.le_self_pow (by decide) _
    rw [mul_pow] at h3
    omega
  have hB : scaleCountBound a.n a.S ≤ 55 * a.X ^ 7 := by
    have : 1 ≤ a.X ^ 7 := Nat.one_le_pow _ _ a.positive
    change 54 * a.X ^ 7 + 1 ≤ _
    omega
  have hW := wcap_le a
  unfold basicCredit
  rw [slotPolynomial, Polynomial.atInput]
  generalize (8 * 32 ^ 14) ^ 8 * 2 ^ 752 * 10 ^ 60 = K at hW ⊢
  generalize a.n + 1 + 2 * (a.n + 2) ^ 2 = A at hA ⊢
  generalize scaleCountBound a.n a.S = Sc at hB ⊢
  generalize Wcap a.n a.S = W at hW ⊢
  generalize a.X = X at hA hB hW ⊢
  generalize (3 : ℕ) ^ a.n = e at hW ⊢
  calc
    A * (Sc * W) ≤ (9 * X ^ 2) * ((55 * X ^ 7) * (e * (K * X ^ 880))) :=
      Nat.mul_le_mul hA (Nat.mul_le_mul hB hW)
    _ = e * ((9 * 55 * K) * X ^ 889) := by ring
    _ ≤ e * ((9 * 55 * K + 1) * X ^ 889) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- The layout is valid for every callback and basic price. -/
theorem layout_valid (callback basic : Polynomial) : (layout.prices callback basic).Valid where
  width_cover a := stdWidth_le_coordinate a
  slot_cover a := slot_requirement_le a

end LinftySVP.Layered.Enumeration.Resources
