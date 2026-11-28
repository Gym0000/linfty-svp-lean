import LinftySVP.Layered.Impl.Gamma.Scalar

/-! Compilation of the positive integer formulas used by Gamma. A formula
can only read one of the five initialized parameter registers. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Formula
open Algorithm Structured Kit

inductive Field
  | dim | inputLength | depth | root | height
  deriving DecidableEq

def Field.addr : Field → Fin 256
  | .dim => 5 | .inputLength => 69 | .depth => 92 | .root => 126 | .height => 67

abbrev Values := Field → ℕ

structure Entry (v : Values) (m : Memory) : Prop where
  field : ∀ f, m f.addr.val = v f
  one : m 9 = 1
  zero : m 10 = 0

inductive Operation | add | mul | pow deriving DecidableEq

def Operation.eval : Operation → ℕ → ℕ → ℕ
  | .add => (·+·) | .mul => (·*·) | .pow => (·^·)

def Operation.valid : Operation → ℕ → ℕ → Prop
  | .add, _, _ => True
  | .mul, a, b => 0 < a ∧ 0 < b
  | .pow, a, b => 2 ≤ a ∧ 0 < b

private theorem Operation.operands {op : Operation} {x y : ℕ} (good : op.valid x y) :
    x ≤ op.eval x y ∧ y ≤ op.eval x y := by
  cases op with
  | add => exact ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩
  | mul => exact ⟨Nat.le_mul_of_pos_right _ good.2,Nat.le_mul_of_pos_left _ good.1⟩
  | pow =>
    refine ⟨Nat.le_self_pow good.2.ne' _, Nat.lt_two_pow_self.le.trans ?_⟩
    exact Nat.pow_le_pow_left good.1 _

def reg (r : ℕ) : Fin 256 := ⟨r%256,Nat.mod_lt _ (by decide)⟩
theorem reg_val {r : ℕ} (h : r < 256) : (reg r).val = r := Nat.mod_eq_of_lt h

def move (dst src : Fin 256) : Ops := [.add dst src 10]
def stack (r : ℕ) : Finset ℕ := Finset.Ico r 256 ∪ {ctl}

theorem stack_mono {r s : ℕ} (h : r ≤ s) : stack s ⊆ stack r := by
  intro i hi
  simp only [stack,Finset.mem_union,Finset.mem_Ico] at hi ⊢
  exact hi.elim (fun h' => Or.inl ⟨h.trans h'.1,h'.2⟩) Or.inr

theorem Entry.keep {v : Values} {m u : Memory} {r : ℕ} (start : Entry v m)
    (frame : SameOutside (stack r) m u) (lo : 150 ≤ r) : Entry v u := by
  refine ⟨fun f => (frame _ ?_).trans (start.field f),
    (frame _ (by simp [stack,show ctl = 256 from rfl]; omega)).trans start.one,
    (frame _ (by simp [stack,show ctl = 256 from rfl]; omega)).trans start.zero⟩
  cases f <;> simp [Field.addr,stack,show ctl = 256 from rfl] <;> omega

def Operation.text (op : Operation) (r : ℕ) : Text :=
  let a := reg r
  let b := reg (r+1)
  let c := reg (r+2)
  match op with
  | .add => block [.add a a b]
  | .mul => block [.mul a a b]
  | .pow => .seq (Scalar.power a b c) (block (move a c))

def Operation.fee (op : Operation) (y : ℕ) : ℕ :=
  match op with
  | .add | .mul => 1
  | .pow => 5*y+5

inductive Expr
  | const (x : ℕ)
  | read (f : Field)
  | bin (op : Operation) (a b : Expr)

def Expr.value (v : Values) : Expr → ℕ
  | .const x => x
  | .read f => v f
  | .bin op a b => op.eval (a.value v) (b.value v)

def Expr.valid (v : Values) : Expr → Prop
  | .const _ | .read _ => True
  | .bin op a b => a.valid v ∧ b.valid v ∧ op.valid (a.value v) (b.value v)

def Expr.slots : Expr → ℕ
  | .const _ | .read _ => 1
  | .bin _ a b => max 3 (max a.slots (b.slots+1))

def Expr.fee (v : Values) : Expr → ℕ
  | .const _ | .read _ => 1
  | .bin op a b => a.fee v+(b.fee v+op.fee (b.value v))

def Expr.text (r : ℕ) : Expr → Text
  | .const x => block [.const (reg r) x]
  | .read f => block (move (reg r) f.addr)
  | .bin op a b => .seq (a.text r) (.seq (b.text (r+1)) (op.text r))

private def Evaluates (w : Window) (b r : ℕ) (t : Text) (m : Memory) (k value : ℕ) : Prop :=
  ∃ u, Charge.Steps w b t m u k ∧ SameOutside (stack r) m u ∧ u r = value

local macro "formula_eval" : tactic => `(tactic|
  simp [Scalar.checked,writesIn,evalBlock,Named.Op.lower,bank,Op.instruction,Op.writeAddress,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,stack, *] <;> omega)

private theorem direct {w : Window} {b r k value : ℕ} {m : Memory} {ops : Ops}
    (width : b ≤ (w.env 0).width) (safe : Scalar.checked w.hi b ops m)
    (writes : writesIn (stack r) ops m) (fee : ops.length = k)
    (out : evalBlock ops m r = value) : Evaluates w b r (block ops) m k value :=
  ⟨_,fee ▸ safe.block width,evalBlock_frame writes,out⟩

private theorem bin_run {w : Window} {b r x y : ℕ} {m : Memory} (op : Operation)
    (room : 256 < w.hi) (hi : r+2 < 256) (lo : 150 ≤ r) (one : m 9 = 1) (zero : m 10 = 0)
    (fits : b ≤ (w.env 0).width) (bPos : 1 ≤ b) (valid : op.valid x y)
    (ox : m r = x) (oy : m (r+1) = y) (word : addressBits (op.eval x y) ≤ b) :
    Evaluates w b r (op.text r) m (op.fee y) (op.eval x y) := by
  have a := reg_val (r := r) (by omega)
  have c := reg_val (r := r+1) (by omega)
  have d := reg_val hi
  have zw : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have xw : addressBits x ≤ b := (Nat.size_le_size (Operation.operands valid).1).trans word
  have yw : addressBits y ≤ b := (Nat.size_le_size (Operation.operands valid).2).trans word
  cases op with
  | add =>
    unfold Operation.text Operation.fee Operation.eval
    exact direct fits (by formula_eval) (by formula_eval) rfl (by formula_eval)
  | mul =>
    unfold Operation.text Operation.fee Operation.eval
    exact direct fits (by formula_eval) (by formula_eval) rfl (by formula_eval)
  | pow =>
    have a' : m (reg r).val = (x : ℤ) := by rwa [a]
    have c' : m (reg (r+1)).val = (y : ℤ) := by rwa [c]
    obtain ⟨v, first, frame, power⟩ := Scalar.power_run
      (base := reg r) (exp := reg (r+1)) (dst := reg (r+2))
      (by rw [a,c]; omega) (by rw [a,d]; omega) (by rw [c,d]; omega)
      (by rw [c]; omega) (by rw [d]; omega) (show 1 ≤ x from (by decide : 1 ≤ 2).trans valid.1)
      room bPos fits xw yw word a' c' one
    have vp : v (r+2) = ((x^y : ℕ) : ℤ) := by rwa [d] at power
    have vz : v 10 = 0 := (frame _ (by simp [Scalar.powerWrites,c,d,show ctl = 256 from rfl]; omega)).trans zero
    let ops := move (reg r) (reg (r+2))
    have wr : bits ((x : ℤ)^y) ≤ b := by
      rw [← Int.natCast_pow]
      exact word
    have safe : Scalar.checked w.hi b ops v := by unfold ops move; formula_eval
    have out : evalBlock ops v r = ((x^y : ℕ) : ℤ) := by unfold ops move; formula_eval
    have ff : Scalar.powerWrites (reg (r+1)) (reg (r+2)) ⊆ stack r := by
      intro i
      simp [Scalar.powerWrites,stack,c,d,show ctl = 256 from rfl]
      omega
    refine ⟨_,?_,(frame.mono ff).trans (evalBlock_frame (by (unfold ops move; formula_eval))),out⟩
    change Charge.Steps w b (.seq (Scalar.power (reg r) (reg (r+1)) (reg (r+2))) (block ops))
      m (evalBlock ops v) (5*y+5)
    exact first.seq (safe.block fits)

private theorem step_bin {w : Window} {b r : ℕ} {m : Memory} {v : Values}
    {t u k : Text} {I J K x y value : ℕ}
    (lo : 150 ≤ r) (hr : r < 256) (data : Entry v m)
    (first : Evaluates w b r t m I x)
    (second : ∀ m, Entry v m → Evaluates w b (r+1) u m J y)
    (third : ∀ m, Entry v m → m r = x → m (r+1) = y → Evaluates w b r k m K value) :
    Evaluates w b r (.seq t (.seq u k)) m (I+(J+K)) value := by
  obtain ⟨s,st,fs,hx⟩ := first
  obtain ⟨q,qt,fq,hy⟩ := second s (data.keep fs lo)
  have keepR : r ∉ stack (r+1) := by
    simp [stack,show ctl = 256 from rfl]
    omega
  have before := fs.trans (fq.mono (stack_mono (Nat.le_succ r)))
  obtain ⟨last,path,keep,out⟩ := third q (data.keep before lo) ((fq _ keepR).trans hx) hy
  exact ⟨last,st.seq (qt.seq path),before.trans keep,out⟩

theorem Expr.run {w : Window} {b : ℕ} {v : Values} (e : Expr)
    (room : 256 < w.hi) (fit : b ≤ (w.env 0).width) (bPos : 1 ≤ b)
    (valid : e.valid v) (word : addressBits (e.value v) ≤ b)
    {r : ℕ} {m : Memory} (lo : 150 ≤ r) (hi : r+e.slots ≤ 256) (entry : Entry v m) :
    ∃ u, Charge.Steps w b (e.text r) m u (e.fee v) ∧
      SameOutside (stack r) m u ∧ u r = (e.value v : ℤ) := by
  change Evaluates w b r (e.text r) m (e.fee v) (e.value v)
  induction e generalizing r m with
  | const x =>
    have a := reg_val (by (simp [Expr.slots] at hi; omega))
    have xw : addressBits x ≤ b := word
    unfold Expr.text Expr.fee Expr.value
    exact direct fit (by formula_eval) (by formula_eval) rfl (by formula_eval)
  | read f =>
    have a := reg_val (by (simp [Expr.slots] at hi; omega))
    have keep := entry.field f
    have fHi := f.addr.isLt.trans room
    have z := entry.zero
    have w0 : bits (0 : ℤ) ≤ b := Nat.zero_le _
    have fw : addressBits (v f) ≤ b := word
    unfold Expr.text Expr.fee Expr.value move
    exact direct fit (by formula_eval) (by formula_eval) rfl (by formula_eval)
  | bin op a c ia ic =>
    obtain ⟨ag,cg,good⟩ := valid
    have aw := (Nat.size_le_size (Operation.operands good).1).trans word
    have cw := (Nat.size_le_size (Operation.operands good).2).trans word
    simp only [Expr.slots] at hi
    change Evaluates w b r (.seq (a.text r) (.seq (c.text (r+1)) (op.text r))) m
      (a.fee v+(c.fee v+op.fee (c.value v))) _
    exact step_bin lo (by omega) entry (ia ag aw lo (by omega) entry)
      (fun _ h => ic cg cw (by omega) (by omega) h)
      (fun _ h x y => bin_run op room (by omega) lo h.one h.zero fit bPos good x y word)

end LinftySVP.Layered.Main.Impl.Gamma.Formula
