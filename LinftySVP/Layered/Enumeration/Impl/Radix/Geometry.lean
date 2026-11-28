import LinftySVP.Layered.Enumeration.Impl.Radix.Code

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input Window cap rootWindow stdWidth)
open Main.Impl.Kit
open Main.Impl.Terminal.Directory.Sort (Separate)

abbrev liveCount {n : ℕ} (j : Journal n) := j.rows.length - j.first

def rowsBase (p : Prices) (a : Input) := p.logBase a + 4
def rowBase (p : Prices) (a : Input) (i : ℕ) := rowsBase p a + i * (3*a.n)
def keyBase (p : Prices) (a : Input) (i : ℕ) := rowBase p a i + 2*a.n
def bufferA (p : Prices) (a : Input) := p.indexA a + 64
def bufferB (p : Prices) (a : Input) := p.indexB a + 64
def vectorBase (p : Prices) (a : Input) (i : ℕ) := p.vectors a + 2 + i * (2*a.n)

theorem root_cap (a : Input) : 265 ≤ cap a.n a.S := by
  unfold cap Main.bootstrapWords
  omega

theorem log_low (p : Prices) (a : Input) : 264 < p.logBase a :=
  (root_cap a).trans (Nat.le_add_right ..)

theorem log_index (p : Prices) (a : Input) : rowsBase p a ≤ p.indexA a :=
  Nat.le_add_right .. 

theorem arena_eq (p : Prices) (a : Input) : (p.window a).hi = vectorBase p a (p.slots a) := rfl

theorem slot_le (p : Prices) (a : Input) (i : ℕ) (hi : i ≤ p.slots a) :
    rowBase p a i ≤ p.indexA a :=
  Nat.add_le_add_left (Nat.mul_le_mul_right (3*a.n) hi) _

theorem row_next (p : Prices) (a : Input) (i : ℕ) :
    rowBase p a (i+1) = rowBase p a i + 3*a.n := by
  simp [rowBase, Nat.add_mul, Nat.add_assoc]

theorem row_before_index {p : Prices} {a : Input} {i : ℕ} (hi : i < p.slots a) :
    keyBase p a i + a.n ≤ p.indexA a := by
  rw [keyBase, show rowBase p a i + 2*a.n + a.n = rowBase p a (i+1) by rw [row_next]; omega]
  exact slot_le p a _ hi

theorem vector_le (p : Prices) (a : Input) (i : ℕ) (hi : i ≤ p.slots a) :
    vectorBase p a i ≤ (p.window a).hi :=
  Nat.add_le_add_left (Nat.mul_le_mul_right (2*a.n) hi) _

theorem vector_next (p : Prices) (a : Input) (i : ℕ) :
    vectorBase p a (i+1) = vectorBase p a i + 2*a.n := by
  simp [vectorBase, Nat.add_mul, Nat.add_assoc]

theorem buffers_bounds (p : Prices) (a : Input) :
    p.indexA a + 44 ≤ bufferA p a ∧ p.indexA a + 44 ≤ bufferB p a ∧
    bufferA p a + 2*p.slots a ≤ bufferB p a ∧ bufferB p a + 2*p.slots a + 12 = p.vectors a := by
  unfold bufferA bufferB Prices.vectors Prices.indexB
  omega

theorem window_low (p : Prices) (a : Input) : 264 < (p.window a).hi :=
  (log_low p a).trans (p.handle_addresses_lt a).1

theorem slots_width (p : Prices) (a : Input) {i : ℕ} (h : i ≤ p.slots a) :
    bits (i : ℤ) ≤ ((p.window a).env 0).width :=
  Write.addrWidth _ (h.trans (p.handle_addresses_lt a).2.2.2.2.le)

theorem literal_width (p : Prices) (a : Input) {i : ℕ} (h : i ≤ 264) :
    bits (i : ℤ) ≤ ((p.window a).env 0).width :=
  Write.addrWidth _ (h.trans (window_low p a).le)

theorem size_modulus (k : ℕ) : (2^k-1).size = k := by
  cases k with
  | zero => simp
  | succ m =>
    apply le_antisymm
    · exact Nat.size_le.mpr (Nat.sub_lt (Nat.two_pow_pos (m+1)) (by decide))
    · apply Nat.lt_size.mpr
      rw [pow_succ]
      omega

theorem key_width (p : Prices) (a : Input) : p.keyWidth a + 3 ≤ ((p.window a).env 0).width := by
  simp only [Prices.window, Window.env]
  omega

theorem keyWidth_ge_H (p : Prices) (a : Input) : p.coordinate.atInput a + 2 ≤ p.keyWidth a :=
  Nat.le_mul_of_pos_left _ a.valid.1

theorem pow_width (p : Prices) (a : Input) {k : ℕ} (h : k ≤ p.keyWidth a) :
    bits ((2^k : ℕ) : ℤ) ≤ ((p.window a).env 0).width := by
  apply le_trans _ (key_width p a)
  change Nat.size (2^k) ≤ p.keyWidth a + 3
  apply Nat.size_le.mpr
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem nat_width_of_le {p : Prices} {a : Input} {b c : ℕ} (h : b ≤ c)
    (w : bits (c : ℤ) ≤ ((p.window a).env 0).width) :
    bits (b : ℤ) ≤ ((p.window a).env 0).width :=
  (Nat.size_le_size h).trans w

theorem width_pow_bound (p : Prices) (a : Input) {b : ℕ} (h : b ≤ 2^(p.keyWidth a)) :
    bits (b : ℤ) ≤ ((p.window a).env 0).width :=
  nat_width_of_le h (pow_width p a le_rfl)

end LinftySVP.Layered.Enumeration.Impl.Radix
