import LinftySVP.Layered.Impl.Grid.Bounds
import LinftySVP.Layered.Impl.Grid.Publish

namespace LinftySVP.Layered.Main.Impl.Grid.SuccessBounds
open Algorithm Structured Model
open scoped Matrix
open private Candidate.IntegerPreimage.matrix_vec_magnitude from LinftySVP.Layered.Impl.Candidate

def items {n} {d : GridData n} (f : IntegerForm d) (k : ℕ) : List Rows.Item :=
  let x := residues (n := n) (period d) k
  List.ofFn (fun i => (x i, f.basis.mulVec (coords f x) i))

theorem output {n} (mode : Mode) {d : GridData n} (f : IntegerForm d) (k : ℕ) :
    Publish.payload mode d f.scale (items f k) = resultWords mode d (point d k) := by
  have h : Rows.encoded d.delta.num d.delta.den f.scale (items f k) = wordsV (point d k) := by
    simp only [Rows.encoded,items,List.flatMap_def,List.map_ofFn,Function.comp_def,wordsV]
    congr 1
    apply congrArg List.ofFn
    funext i
    exact congrArg wordsQ (point_eq f k i).symm
  cases mode <;> simp [Publish.payload,PublishPrefix.headWords,h,resultWords]

def K (n b : ℕ) := 2^(4*b+2*n+1)

private theorem small_mul {x y a b : ℕ} (h : x ≤ 2^a) (j : y ≤ 2^b) :
    x*y ≤ 2^(a+b) := (Nat.mul_le_mul h j).trans_eq (pow_add ..).symm

theorem inputs {n} {d : GridData n} {T : ℕ} (hn : 0<n) (nz : d.gamma.basis.det≠0)
    (h : Bounds.Inputs d T) (k : ℕ) :
    let f := Gram.form d hn nz
    let b := Bounds.budget n T
    Products.matrixWidth f.basis b ∧ Products.matrixWidth f.coeff b ∧
      Products.vectorWidth (residues (n := n) (period d) k) b ∧
      ∀ r ∈ items f k, ∀ z ∈ Rows.words d.delta.num d.delta.den f.scale r,
        z.natAbs ≤ K n b := by
  let f := Gram.form d hn nz
  let b := Bounds.budget n T
  let x := residues (n := n) (period d) k
  obtain ⟨sc,cm⟩ := Bounds.clear_width h
  obtain ⟨D,cf,_⟩ := Bounds.form_bounds hn nz h
  obtain ⟨cw,_,dw,hw,_⟩ := Bounds.sizes n T
  have exp (i : ℕ) (hi : i ≤ b) : 2^i ≤ 2^b := Nat.pow_le_pow_right (by decide) hi
  have tw : T ≤ b := by unfold b Bounds.budget; ring_nf; omega
  have bs : Products.matrixWidth f.basis b := fun i j => (cm i j).trans (exp _ (by omega))
  have cs : Products.matrixWidth f.coeff b := fun i j => (cf i j).trans (exp _ (by omega))
  have periodSmall : period d ≤ 2^b := by
    rw [period_eq f]
    exact (Nat.div_le_self ..).trans (D.trans (exp _ (by omega)))
  have digits : Products.vectorWidth x b := fun i => by
    change (↑(digit (period d) k i.val):ℤ).natAbs ≤ 2^b
    rw [Int.natAbs_natCast]
    exact (Nat.mod_lt _ f.radix_pos).le.trans periodSmall
  have first : Products.vectorWidth (f.coeff.mulVec x) (2*b+n) := by
    rw [two_mul]; exact Candidate.IntegerPreimage.matrix_vec_magnitude cs digits
  have quotient : Products.vectorWidth (coords f x) (2*b+n) := fun i =>
    (Int.natAbs_ediv_le_natAbs ..).trans (first i)
  have second := Candidate.IntegerPreimage.matrix_vec_magnitude bs quotient
  have scale : f.scale ≤ 2^b := sc.trans (exp _ (by have := cw; unfold Bounds.clearBits at this; omega))
  have mn := h.meshNum.trans (exp _ tw)
  have md := h.meshDen.trans (exp _ tw)
  refine ⟨bs,cs,digits,?_⟩
  rintro r hr z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  let y := f.basis.mulVec (coords f x) i
  have yw : y.natAbs ≤ 2^(3*b+2*n) :=
    (second i).trans_eq (congrArg (fun e : ℕ => 2^e) (by ring))
  have v1 : (x i*d.delta.num).natAbs ≤ 2^(2*b) := by
    rw [Int.natAbs_mul,two_mul]; exact small_mul (digits i) mn
  have v2 : (x i*d.delta.num*f.scale).natAbs ≤ 2^(3*b) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,show 3*b=2*b+b by omega]; exact small_mul v1 scale
  have v3 : (y*d.delta.den).natAbs ≤ 2^(4*b+2*n) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,show 4*b+2*n=(3*b+2*n)+b by omega]; exact small_mul yw md
  have v4 : (Canonical.num d.delta.num (x i) f.scale y d.delta.den).natAbs ≤ K n b := by
    unfold Canonical.num K
    rw [mul_comm d.delta.num (x i),pow_succ]
    have e := v2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*b ≤ 4*b+2*n))
    exact (Int.natAbs_sub_le ..).trans (by omega)
  have v5 : d.delta.den*f.scale ≤ 2^(2*b) := by rw [two_mul]; exact small_mul md scale
  have lift (u e : ℕ) (h : u ≤ 2^e) (ub : e ≤ 4*b+2*n+1) := h.trans (Nat.pow_le_pow_right (by decide) ub)
  change z ∈ Rows.words d.delta.num d.delta.den f.scale (x i,y) at hz
  simp only [Rows.words,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try simp only [Int.natAbs_natCast]
  all_goals change _ ≤ 2^(4*b+2*n+1)
  all_goals first
    | exact v4
    | exact lift _ _ (digits i) (by omega)
    | exact lift _ _ mn (by omega)
    | exact lift _ _ scale (by omega)
    | exact lift _ _ yw (by omega)
    | exact lift _ _ md (by omega)
    | exact lift _ _ v1 (by omega)
    | exact lift _ _ v2 (by omega)
    | exact lift _ _ v3 (by omega)
    | exact lift _ _ v5 (by omega)

theorem window {a : Input} {w : Window} (fits : stdWidth a ≤ w.width) :
    let b := Bounds.budget a.n (payloadBits a)
    2*(2*b+a.n)+a.n+1 ≤ (w.env 0).width ∧ (K a.n b).size ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have t : a.n ≤ X := by unfold X; omega
  have pos : 1 ≤ X := by unfold X; omega
  have nle := t.trans (Nat.le_self_pow (by decide : 6 ≠ 0) X)
  have b6 := (Bounds.budget_fits a).trans (Nat.pow_le_pow_right pos (by decide : 2 ≤ 6))
  have f : 100*X^6 ≤ w.width := fits
  have e : w.width ≤ (w.env 0).width := by simp [Window.env]; omega
  have ub := Nat.one_le_pow 6 X pos
  simp only [K,Nat.size_pow]
  constructor <;> omega

end LinftySVP.Layered.Main.Impl.Grid.SuccessBounds
