import LinftySVP.Layered.Impl.Merge.WireFacts
import LinftySVP.Algorithm.Constructors.ExpressionsWidths

/-! Width propagation for the fixed, direct-register arithmetic blocks of the
parameter producer. Only operands read before the first write need an entry
bound. Each multiplication at most doubles the current binary width. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Scalar
open Algorithm Structured Kit Constructors.Expressions

def loweredOps (ops : Ops) := ops.map fun op => op.lower bank 0
def reads (ops : Ops) := Widths.requiredInputs (loweredOps ops) ∅
def allowed (ops : Ops) := ∀ op ∈ loweredOps ops, ArithmeticOp op
def literals (ops : Ops) (B : ℕ) := ∀ d z, Op.const d z ∈ loweredOps ops → bits z ≤ B

private theorem wordFit {op : Named.Op Machine.Reg} {w : Window} {m : Memory} {B}
    (arith : ArithmeticOp (op.lower bank 0)) (reg : 256 < w.hi)
    (read : Widths.Bounds m (fun _ => B) (Widths.reads (op.lower bank 0)))
    (literal : ∀ d z, op.lower bank 0 = .const d z → bits z ≤ B) (room : B ≤ (w.env 0).width) :
    safeOp w m (op.lower bank 0) := by
  cases op <;> simp_all [Named.Op.lower,bank,ArithmeticOp,safeOp,Widths.Bounds,Widths.reads,
    Op.instruction,operands,memoryAddresses] <;> omega

private theorem stepBound {op : Op} (a : ArithmeticOp op) (B : ℕ) (pos : 0 < B)
    (lit : ∀ d z, op = .const d z → bits z ≤ B) :
    ∀ i, Widths.step op (fun _ => B) i ≤ 2*B := by
  have val : Widths.resultWidth op (fun _ => B) ≤ 2*B := by
    cases op <;> simp_all [Widths.resultWidth,ArithmeticOp] <;> omega
  intro i; simp only [Widths.step,Function.update_apply]
  split <;> omega

theorem safe {w : Window} (ops : Ops) (m : Memory) (B : ℕ)
    (arith : allowed ops) (lit : literals ops B) (inputs : ∀ i ∈ reads ops, bits (m i) ≤ B)
    (room : 256 < w.hi) (pos : 0 < B) (cap : 2^ops.length*B ≤ (w.env 0).width) :
    safeBlock w ops m := by
  induction ops generalizing m B with
  | nil => trivial
  | cons op ops ih =>
    let x := op.lower bank 0
    have pure : ArithmeticOp x := arith x (by simp [x,loweredOps])
    have lc (d z) (eq : x = .const d z) := lit d z (by change Op.const d z ∈ x::_; simp [eq])
    have rs (i) (hi : i ∈ Widths.reads x) := inputs i (Finset.mem_union_left _ hi)
    have enough : B ≤ (w.env 0).width := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(op::ops).length)).trans cap
    refine ⟨arithmetic_not_fair pure,wordFit pure room rs lc enough,?_⟩
    apply ih _ (2*B) (fun o ho => arith o (List.mem_cons_of_mem _ ho))
      (fun d z hz => (lit d z (List.mem_cons_of_mem _ hz)).trans (by omega))
    · have next := Widths.step_bounds x pure m (fun _ => B) (reads ops) inputs
      intro i hi; exact (next i hi).trans (stepBound pure B pos lc i)
    · omega
    · simp only [List.length_cons,pow_succ] at cap
      simpa only [Nat.mul_assoc] using cap

/-- A single explicit allowance covers all short scalar blocks, including
the largest literal in the fee formula. Address arithmetic uses separate
checks since a legal window can be placed arbitrarily high. -/
def base (a : Input) := 32*(a.n+a.S+payloadBits a+2)

theorem large (a : Input) : 100000000 ≤ a.n+a.S+payloadBits a+2 := by
  have pow := Nat.one_le_pow 256 (a.n+a.S+2) (by omega)
  unfold payloadBits; omega

theorem room (a : Input) {w : Window} {levels xs} (sz : sized w a levels xs) {n : ℕ} (short : n ≤ 26) :
    2^n*base a ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have huge : 100000000 ≤ X := large a
  have c : 2^n ≤ 2^26 := Nat.pow_le_pow_right (by decide) short
  have step : 2^26*32 ≤ 100*X^5 := by
    have pow := Nat.le_self_pow (by decide : 5 ≠ 0) X
    omega
  have bound : 2^n*base a ≤ stdWidth a := calc
    _ ≤ (2^26*32)*X := by change 2^n*(32*X) ≤ (2^26*32)*X; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ c
    _ ≤ (100*X^5)*X := Nat.mul_le_mul_right _ step
    _ = stdWidth a := by change _ = 100*X^6; ring
  exact bound.trans (sz.2.trans (by simp [Window.env]; omega))

theorem positive (a : Input) : 0 < base a := by unfold base; omega

theorem threshold (a : Input) : Implementation.ClosureThreshold.width a.n a.S + 2 ≤ base a := by
  unfold base payloadBits bootstrapBits
  omega

theorem address_le_base (a : Input) : addressBits a.n ≤ base a :=
  (Implementation.MatrixParsing.addressBits_le_value _).trans (by unfold base; omega)

end LinftySVP.Layered.Main.Impl.Merge.Scalar
