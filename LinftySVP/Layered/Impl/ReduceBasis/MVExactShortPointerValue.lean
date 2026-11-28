import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceProtected

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm

inductive Floor | any | nonneg | positive | address | scratch
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

inductive Tag | any | literal (z : ℤ) | frame (slot : ℤ)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

structure Value where
  floor : Floor := .any
  tag : Tag := .any
  nullable : Bool := false
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Floor.Valid (fp : ℕ) : Floor → ℤ → Prop
  | .any, _ => True
  | .nonneg, z => 0≤z
  | .positive, z => 1≤z
  | .address, z => 258≤z
  | .scratch, z => (fp:ℤ)+96≤z

def Tag.Valid (fp : ℕ) : Tag → ℤ → Prop
  | .any,_ => True
  | .literal a,z => z=a
  | .frame k,z => z=(fp:ℤ)+k

def Value.Valid (fp : ℕ) (v : Value) (z : ℤ) :=
  v.floor.Valid fp z ∧ v.tag.Valid fp z ∧ (v.nullable=true → z=0 ∨ (fp:ℤ)+96≤z)

def literal (z : ℤ) : Value :=
  ⟨if 258≤z then .address else if 0<z then .positive else if 0≤z then .nonneg else .any,
    .literal z,decide (z=0)⟩

def frame (k : ℤ) : Value :=
  ⟨if 96≤k then .scratch else if 0≤k then .address else .any,.frame k,decide (96≤k)⟩

theorem valid_empty (fp : ℕ) (z : ℤ) : ({} : Value).Valid fp z := ⟨trivial,trivial,by simp⟩

theorem valid_literal (fp : ℕ) (z : ℤ) : (literal z).Valid fp z := by
  unfold Value.Valid literal
  split_ifs <;> simp_all [Floor.Valid,Tag.Valid]
  all_goals omega

theorem valid_frame {fp : ℕ} (high : 257<fp) (k : ℤ) : (frame k).Valid fp (fp+k) := by
  unfold Value.Valid frame
  split_ifs <;> simp_all [Floor.Valid,Tag.Valid]
  all_goals omega

def Floor.order : Floor → ℕ | .any => 0 | .nonneg => 1 | .positive => 2 | .address => 3 | .scratch => 4

theorem Floor.weaken {fp : ℕ} {a b : Floor} {z : ℤ} (high : 257<fp)
    (order : b.order≤a.order) (h : a.Valid fp z) : b.Valid fp z := by
  cases a <;> cases b <;> simp_all [Floor.order,Floor.Valid] <;> omega

def Value.provides (a b : Value) :=
  decide (b.floor.order≤a.floor.order) && (b.tag==.any || a.tag==b.tag) &&
    (!b.nullable || a.nullable || a.floor==.scratch)

theorem Value.weaken {fp : ℕ} (high : 257<fp) {a b : Value} {z : ℤ}
    (h : a.Valid fp z) (pass : a.provides b=true) : b.Valid fp z := by
  obtain ⟨⟨bound,tag⟩,maybe⟩ := Bool.and_eq_true_iff.mp pass |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨Floor.weaken high (of_decide_eq_true bound) h.1,?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp tag with blank|same
    · rw [beq_iff_eq.mp blank]; trivial
    · rw [←beq_iff_eq.mp same]; exact h.2.1
  · intro enabled
    simp only [enabled,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at maybe
    rcases maybe with maybe|ff
    · exact h.2.2 maybe
    · right; have hh := h.1; rwa [ff] at hh

private def larger (a b : Floor) := if a.order≤b.order then b else a
private def smaller (a b : Floor) := if a.order≤b.order then a else b

private def plusFloor (a b : Floor) :=
  if a==.any || b==.any then .any else larger a b

private def timesFloor (a b : Floor) :=
  if 2≤a.order ∧ 2≤b.order then larger a b else smaller a b

private theorem plus_floor {fp : ℕ} (hi : 257<fp) {a b : Floor} {x y : ℤ}
    (hx : a.Valid fp x) (hy : b.Valid fp y) : (plusFloor a b).Valid fp (x+y) := by
  cases a <;> cases b <;> simp_all [plusFloor,larger,Floor.order,Floor.Valid] <;> omega

private theorem times_floor {fp : ℕ} (hi : 257<fp) {a b : Floor} {x y : ℤ}
    (hx : a.Valid fp x) (hy : b.Valid fp y) : (timesFloor a b).Valid fp (x*y) := by
  have geX (p : 0≤x) (q : 1≤y) := (le_mul_of_one_le_right p q : x≤x*y)
  have geY (p : 1≤x) (q : 0≤y) := (le_mul_of_one_le_left q p : y≤x*y)
  cases a <;> cases b <;> simp_all [timesFloor,smaller,larger,Floor.order,Floor.Valid] <;>
    first | positivity | omega

def add (a b : Value) :=
  match a.tag,b.tag with
  | .literal x,.literal y => literal (x+y)
  | .frame x,.literal y | .literal x,.frame y => frame (x+y)
  | .literal 0,_ => b
  | _,.literal 0 => a
  | _,_ => ⟨plusFloor a.floor b.floor,.any,false⟩

theorem valid_add {fp : ℕ} (high : 257<fp) {a b : Value} {x y : ℤ}
    (ha : a.Valid fp x) (hb : b.Valid fp y) : (add a b).Valid fp (x+y) := by
  have h := ha.2.1; have j := hb.2.1
  unfold add
  split <;> simp_all [Tag.Valid] <;>
    first | exact valid_literal .. | (convert valid_frame high _ using 1 <;> ring) | exact ⟨plus_floor high ha.1 hb.1,trivial,by simp⟩

def mul (a b : Value) :=
  match a.tag,b.tag with
  | .literal x,.literal y => literal (x*y)
  | .literal 0,_ | _,.literal 0 => literal 0
  | .literal 1,_ => b
  | _,.literal 1 => a
  | _,_ => ⟨timesFloor a.floor b.floor,.any,false⟩

theorem valid_mul {fp : ℕ} (high : 257<fp) {a b : Value} {x y : ℤ}
    (ha : a.Valid fp x) (hb : b.Valid fp y) : (mul a b).Valid fp (x*y) := by
  have h := ha.2.1; have j := hb.2.1
  unfold mul
  split <;> simp_all [Tag.Valid] <;>
    first | exact valid_literal .. | exact ⟨times_floor high ha.1 hb.1,trivial,by simp⟩

def sub (a b : Value) :=
  match a.tag,b.tag with
  | .literal x,.literal y | .frame x,.frame y => literal (x-y)
  | _,.literal 0 => a
  | _,.literal 1 => if 2≤a.floor.order then ⟨.nonneg,.any,false⟩ else {}
  | _,_ => {}

theorem valid_sub {fp : ℕ} (high : 257<fp) {a b : Value} {x y : ℤ}
    (ha : a.Valid fp x) (hb : b.Valid fp y) : (sub a b).Valid fp (x-y) := by
  have h := ha.2.1; have j := hb.2.1
  unfold sub
  split <;> simp_all [Tag.Valid]
  all_goals try first | exact valid_literal .. | exact valid_empty ..
  split
  · rename_i pos
    have positive : 1≤x := Floor.weaken (b := .positive) high pos ha.1
    exact ⟨by change 0≤x-1; omega,trivial,by simp⟩
  · exact valid_empty ..

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
