import LinftySVP.Layered.Impl.ReduceBasis.TopWidths
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas


/-! Operand sizes measured in powers of the original input dimension plus its
encoding size. The frozen payload reserves 256 powers before the sixth power
in the public window. Dimensions keep their own degree in matrix operations. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open Impl.ReduceBasis

/-- Integer scale shared by every intermediate in a request. Its 256th
power fits the payload and it dominates both original dimensions. -/
def scale (a : Input) := Nat.nthRoot 256 (payloadBits a)

theorem original_scale (a : Input) : a.n+a.S+2 ≤ scale a := by
  apply (Nat.le_nthRoot_iff (by decide : 256 ≠ 0)).mpr
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^20)).trans (Nat.le_add_left ..)

theorem four (a : Input) : 4 ≤ scale a := by
  have n := a.valid.1
  have s : a.n ≤ a.S := Encoding.basis_dim_le_size a.B
  have h := original_scale a
  omega

theorem two (a : Input) : 2 ≤ scale a := (by decide : 2 ≤ 4).trans (four a)
theorem dimension (a : Input) : a.n ≤ scale a := (show a.n ≤ a.n+a.S+2 by omega).trans (original_scale a)

theorem raise {x u i k : ℕ} (hx : 2 ≤ x) (h : u ≤ x^i) (ik : i ≤ k) : u ≤ x^k :=
  h.trans (Nat.pow_le_pow_right (by omega) ik)

theorem add {x u v i j : ℕ} (hx : 2 ≤ x) (a : u ≤ x^i) (b : v ≤ x^j) :
    u+v ≤ x^(max i j+1) := by
  have hu := raise hx a (Nat.le_max_left i j)
  have hv := raise hx b (Nat.le_max_right i j)
  rw [pow_succ]
  exact (Nat.add_le_add hu hv).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hx)

theorem mul {x u v i j : ℕ} (a : u ≤ x^i) (b : v ≤ x^j) : u*v ≤ x^(i+j) := by
  rw [pow_add]; exact Nat.mul_le_mul a b

theorem power {x u i : ℕ} (k : ℕ) (a : u ≤ x^i) : u^k ≤ x^(i*k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left a _

theorem linear {x u : ℕ} (h : u ≤ x) : u ≤ x^1 := by simpa only [pow_one] using h

theorem literal {x : ℕ} (hx : 2 ≤ x) (u : ℕ) : u ≤ x^u.size :=
  (Nat.lt_size_self u).le.trans (Nat.pow_le_pow_left hx _)

/- Infer a monomial from input bounds, counting the binary length of each
literal. The comparison of exponents also checks that all leaves were bounded. -/
open Lean Meta Elab Tactic in
private partial def powerProof (x hx e : Expr) : MetaM Expr := do
  if e == x then return ← mkAppM ``linear #[← mkAppM ``Nat.le_refl #[x]]
  if e.isAppOf ``HPow.hPow && e.appFn!.appArg! == x then
    return ← mkAppM ``Nat.le_refl #[e]
  for decl in ← getLCtx do
    let t := decl.type.consumeMData
    if (t.isAppOf ``LE.le || t.isAppOf ``Nat.le) && t.appFn!.appArg! == e then
      let b := t.appArg!
      if b == x then return ← mkAppM ``linear #[decl.toExpr]
      if b.isAppOf ``HPow.hPow && b.appFn!.appArg! == x then return decl.toExpr
  if e.isAppOf ``HAdd.hAdd || e.isAppOf ``Nat.add then
    return ← mkAppM ``add #[hx, ← powerProof x hx e.appFn!.appArg!, ← powerProof x hx e.appArg!]
  if e.isAppOf ``HMul.hMul || e.isAppOf ``Nat.mul then
    return ← mkAppM ``mul #[← powerProof x hx e.appFn!.appArg!, ← powerProof x hx e.appArg!]
  if e.isAppOf ``HPow.hPow then
    return ← mkAppM ``power #[e.appArg!, ← powerProof x hx e.appFn!.appArg!]
  if e.isAppOf ``OfNat.ofNat || e.isRawNatLit then return ← mkAppM ``literal #[hx,e]
  throwError "missing input width for {e}"

open Lean Meta Elab Tactic in
elab "c5_width_infer " h:term : tactic => withMainContext do
  let hx ← elabTerm h none
  let x := (← inferType hx).appArg!
  let e := (← getMainTarget).appFn!.appArg!
  let pr ← powerProof x hx e
  unless ← isDefEq (← inferType pr) (← getMainTarget) do throwError "incompatible monomial for {e}"
  closeMainGoal `c5_width_infer pr

macro "c5_width_bound " h:term : tactic => `(tactic| (
  apply raise $h
  · c5_width_infer $h
  · clear * -; first | decide | (norm_num1; omega)))

theorem payload_power (a : Input) : payloadBits a ≤ (scale a)^384 := by
  let x := scale a
  have h := Nat.lt_pow_nthRoot_add_one (by decide : 256 ≠ 0) (payloadBits a)
  have x4 := four a
  calc payloadBits a ≤ (x+1)^256 := h.le
    _ ≤ (2*x)^256 := Nat.pow_le_pow_left (by dsimp [x]; omega) _
    _ = 4^128*x^256 := by rw [mul_pow]; rfl
    _ ≤ x^128*x^256 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left x4 _)
    _ = _ := (pow_add x 128 256).symm

theorem input_power {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) :
    width A ≤ (scale a)^398 := by
  have hp := payload_power a
  have hn := dimension a
  have hx := two a
  exact (Top.reachable_width h).trans (by c5_width_bound hx)

/-- A width with at most 1536 powers of the original input fits the frozen window. -/
theorem std {a : Input} {u k : ℕ} (hu : u ≤ (scale a)^k) (hk : k ≤ 1536) : u ≤ stdWidth a := by
  have p : (scale a)^256 ≤ payloadBits a := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have s : (scale a)^1536 ≤ (a.n+a.S+payloadBits a+2)^6 := by
    rw [show 1536=256*6 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (p.trans (by omega)) _
  exact (raise (two a) hu hk).trans (s.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)))

end LinftySVP.Layered.Main.C5.Widths
