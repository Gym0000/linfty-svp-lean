import LinftySVP.Algorithm.Constructors.Expressions

/-! # Input-only width inference for fixed arithmetic source

The analysis runs on widths, not on intermediate integer values. Backwards
read-before-write analysis restricts entry obligations to actual inputs; old
scratch and unrelated caller cells may have arbitrary widths. All execution,
cost and space facts are transported from the original charged source Proc.
-/

noncomputable section

namespace LinftySVP.Algorithm.Constructors.Expressions

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured

namespace Widths

def reads : Op → Finset ℕ
  | .const _ _ | .fairBit _ => ∅
  | .add _ a b | .sub _ a b | .mul _ a b | .ediv _ a b | .emod _ a b => {a, b}
  | .load _ a => {a}
  | .store a b => {a, b}

/-- Signed Euclidean remainder includes the zero-divisor case, where x % 0 = x. -/
def resultWidth (op : Op) (w : ℕ → ℕ) : ℕ :=
  match op with
  | .const _ z => bits z
  | .add _ a b | .sub _ a b => max (w a) (w b) + 1
  | .mul _ a b => w a + w b
  | .ediv _ a _ => w a
  | .emod _ a b => max (w a) (w b)
  | _ => 0

def step (op : Op) (w : ℕ → ℕ) : ℕ → ℕ :=
  Function.update w (op.writeAddress 0) (resultWidth op w)

def requiredInputs : List Op → Finset ℕ → Finset ℕ
  | [], needed => needed
  | op :: ops, needed => reads op ∪ (requiredInputs ops needed).erase (op.writeAddress 0)

def Bounds (m : Memory) (w : ℕ → ℕ) (cells : Finset ℕ) : Prop :=
  ∀ a ∈ cells, bits (m a) ≤ w a

theorem bits_emod_le (x y : ℤ) : bits (x % y) ≤ max (bits x) (bits y) := by
  by_cases hy : y = 0
  · simp [hy]
  · have hnonneg := Int.emod_nonneg x hy
    have hlt := Int.emod_lt x hy
    exact (Nat.size_le_size (by omega)).trans (le_max_right _ _)

theorem result_bound (op : Op) (h : ArithmeticOp op) (m : Memory) (w : ℕ → ℕ)
    (hw : Bounds m w (reads op)) :
    bits (op.eval m false (op.writeAddress 0)) ≤ resultWidth op w := by
  have hr : ∀ a ∈ reads op, bits (m a) ≤ w a := hw
  cases op with
  | const d z => simp [Op.eval, Op.writeAddress, resultWidth]
  | add d a b =>
      simpa [Op.eval, Op.writeAddress, resultWidth] using
        Random.bits_add_le (m a) (m b)
          ((hr a (by simp [reads])).trans (le_max_left _ _))
          ((hr b (by simp [reads])).trans (le_max_right _ _))
  | sub d a b =>
      simpa [Op.eval, Op.writeAddress, resultWidth] using
        Random.bits_sub_le (m a) (m b)
          ((hr a (by simp [reads])).trans (le_max_left _ _))
          ((hr b (by simp [reads])).trans (le_max_right _ _))
  | mul d a b =>
      simpa [Op.eval, Op.writeAddress, resultWidth] using
        (Random.bits_mul_le (m a) (m b)).trans
          (Nat.add_le_add (hr a (by simp [reads])) (hr b (by simp [reads])))
  | ediv d a b =>
      simpa [Op.eval, Op.writeAddress, resultWidth] using
        (Implementation.bits_ediv_le (m a) (m b)).trans (hr a (by simp [reads]))
  | emod d a b =>
      simpa [Op.eval, Op.writeAddress, resultWidth] using
        (bits_emod_le (m a) (m b)).trans
          (max_le_max (hr a (by simp [reads])) (hr b (by simp [reads])))
  | load _ _ | store _ _ | fairBit _ => simp [ArithmeticOp] at h

theorem step_bounds (op : Op) (h : ArithmeticOp op) (m : Memory) (w : ℕ → ℕ)
    (needed : Finset ℕ)
    (hw : Bounds m w (reads op ∪ needed.erase (op.writeAddress 0))) :
    Bounds (op.eval m false) (step op w) needed := by
  intro a ha
  by_cases heq : a = op.writeAddress 0
  · subst a
    simpa [step] using result_bound op h m w (fun b hb => hw b (by simp [hb]))
  · have hwrite : op.writeAddress m = op.writeAddress 0 := by
      cases op <;> simp_all [ArithmeticOp, Op.writeAddress]
    rw [op.eval_preserves m false a (by simpa [hwrite] using heq)]
    simpa [step, heq] using hw a (by simp [ha, heq])

end Widths

namespace Expr

end Expr
end LinftySVP.Algorithm.Constructors.Expressions
