import LinftySVP.Layered.Impl.Leaf.Limit
import LinftySVP.Layered.Impl.ReduceBasis.DotProduct

/-! Physical dot product, floor and half-open comparisons for a leaf proposal. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.Geometry

open Algorithm Structured Model Kit ReduceBasis

private def floorOps : Ops := [.ediv 55 10 11, .const 56 1]
def floorCode : Text := block floorOps
def floorWrites : Finset ℕ := {55,56}

private def testOps : Ops :=
  [.mul 59 10 58, .mul 60 57 11, .sub 61 59 60, .const 64 1,
   .add 61 61 64, .add 63 59 60, .const 64 0, .sub 63 64 63]

private def reject : Text := block [.const 62 0]
private def accept : Text := block [.const 62 1]
private def test : Text := .ifPos 61 reject (.ifPos 63 reject accept)

/-- The pair in 10/11 is tested against the radius in 57/58. -/
def faceCode : Text := .seq (block testOps) test
def faceWrites : Finset ℕ := insert ctl (Finset.Icc 59 64)

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "leaf_geom" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    floorOps,testOps,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Icc,ite_true,ite_false,zero_sub, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

theorem floor_path {w : Window} {m : Memory} {q : ℚ} {B : ℕ}
    (pair : Rational.Pair m 10 q) (width : Rational.Width q B)
    (room : ctl < w.hi) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock floorOps m
    Steps w floorCode m u 2 ∧ SameOutside floorWrites m u ∧
      Rational.Pair u 55 (⌊q⌋ : ℤ) := by
  change 256 < w.hi at room
  obtain ⟨hn,hd⟩ := pair
  change m 11 = _ at hd
  have wn := width.num
  have wd := width.den
  have one : bits 1 ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have hnum : (⌊q⌋ : ℚ).num = q.num / (q.den : ℤ) := by simpa only [Rat.num_intCast] using (Rat.floor_def' (q := q))
  have hden : (⌊q⌋ : ℚ).den = 1 := by simp
  refine ⟨Steps.block _ (by leaf_geom), evalBlock_frame (by unfold floorWrites; leaf_geom), ⟨?_,?_⟩⟩
  · rw [hnum]; leaf_geom
  · rw [hden]; leaf_geom

private def lhs (q R : ℚ) : ℤ := q.num*R.den
private def rhs (q R : ℚ) : ℤ := R.num*q.den

theorem cross_test (q R : ℚ) :
    (¬ 0 < lhs q R-rhs q R+1 ∧ ¬ 0 < -(lhs q R+rhs q R)) ↔ -R ≤ q ∧ q < R := by
  have dq : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have dR : 0 < (R.den : ℚ) := by exact_mod_cast R.den_pos
  have upper : lhs q R < rhs q R ↔ q < R := by
    conv_rhs => rw [← Rat.num_div_den q,← Rat.num_div_den R]
    rw [div_lt_div_iff₀ dq dR]
    exact_mod_cast (Iff.rfl : lhs q R < rhs q R ↔ _)
  have lower : -rhs q R ≤ lhs q R ↔ -R ≤ q := by
    conv_rhs => rw [← Rat.num_div_den q,← Rat.num_div_den R]
    rw [← neg_div,div_le_div_iff₀ dR dq]
    norm_cast
    simp only [lhs,rhs,neg_mul]
  rw [← upper,← lower]
  omega

private theorem compare_path {w : Window} {m : Memory} {q R : ℚ} {B : ℕ}
    (x : Rational.Pair m 10 q) (y : Rational.Pair m 57 R)
    (xw : Rational.Width q B) (yw : Rational.Width R B)
    (room : ctl < w.hi) (fit : 2*B+2 ≤ (w.env 0).width) :
    let u := evalBlock testOps m
    Steps w (block testOps) m u 8 ∧ SameOutside faceWrites m u ∧
      u 61 = lhs q R-rhs q R+1 ∧ u 63 = -(lhs q R+rhs q R) ∧
      bits (u 61) ≤ (w.env 0).width ∧ bits (u 63) ≤ (w.env 0).width := by
  change 256 < w.hi at room
  obtain ⟨xn,xd⟩ := x
  obtain ⟨rn,rd⟩ := y
  change m 11 = _ at xd
  change m 58 = _ at rd
  obtain ⟨bx,bd⟩ := xw
  obtain ⟨by',bz⟩ := yw
  have left : bits (lhs q R) ≤ 2*B := (Random.bits_mul_le _ _).trans (by omega)
  have right : bits (rhs q R) ≤ 2*B := (Random.bits_mul_le _ _).trans (by omega)
  have diff := Random.bits_sub_le _ _ left right
  have sum := Random.bits_add_le _ _ left right
  have one : bits (1 : ℤ) ≤ (2*B+1) := by change 1 ≤ _; omega
  have inc := Random.bits_add_le _ _ diff one
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have neg : bits (-(lhs q R+rhs q R)) = bits (lhs q R+rhs q R) := by
    simp only [bits,FasterSVP.RAM.bits,Int.natAbs_neg]
  have left' : bits (q.num*(R.den : ℤ)) ≤ 2*B := left
  have right' : bits (R.num*(q.den : ℤ)) ≤ 2*B := right
  have diff' : bits (q.num*(R.den : ℤ)-R.num*(q.den : ℤ)) ≤ 2*B+1 := diff
  have sum' : bits (q.num*(R.den : ℤ)+R.num*(q.den : ℤ)) ≤ 2*B+1 := sum
  have a : evalBlock testOps m 61 = lhs q R-rhs q R+1 := by unfold lhs rhs; leaf_geom
  have b : evalBlock testOps m 63 = -(lhs q R+rhs q R) := by unfold lhs rhs; leaf_geom
  refine ⟨Steps.block _ (by leaf_geom),evalBlock_frame (by unfold faceWrites; leaf_geom),
    a,b,?_,?_⟩
  · rw [a]; omega
  · rw [b,neg]; omega

private theorem test_path {w : Window} {u : Memory} {q R : ℚ} (room : ctl < w.hi)
    (top : u 61 = lhs q R-rhs q R+1) (bottom : u 63 = -(lhs q R+rhs q R))
    (wt : bits (u 61) ≤ (w.env 0).width) (wb : bits (u 63) ≤ (w.env 0).width) :
    ∃ v k, Steps w test u v k ∧ k ≤ 7 ∧ SameOutside faceWrites u v ∧
      (v 62 = 1 ↔ -R ≤ q ∧ q < R) ∧ (v 62 = 0 ∨ v 62 = 1) := by
  have physical : 256 < w.hi := room
  have writes : 62 ∈ faceWrites := by decide
  have control : ctl ∈ faceWrites := Finset.mem_insert_self _ _
  have lit (z : ℤ) (hz : z = 0 ∨ z = 1) :
      Steps w (block [Named.Op.const (62 : Fin 256) z]) u (u.update 62 z) 1 := by
    have word : bits z ≤ (w.env 0).width := by
      rcases hz with rfl|rfl
      · exact Nat.zero_le _
      · exact address_word (by omega : 1 ≤ w.hi)
    exact Steps.block _ (by leaf_geom)
  have set0 := lit 0 (Or.inl rfl)
  have frame0 := (SameOutside.refl faceWrites u).update writes 0
  have frame1 := (SameOutside.refl faceWrites u).update writes 1
  have negTop (h : 0 < u 61) : ¬ (-R ≤ q ∧ q < R) := fun hc =>
    ((cross_test _ _).mpr hc).1 (top ▸ h)
  have negBottom (h : 0 < u 63) : ¬ (-R ≤ q ∧ q < R) := fun hc =>
    ((cross_test _ _).mpr hc).2 (bottom ▸ h)
  unfold test
  by_cases ht : 0 < u 61
  · refine ⟨_,_,Steps.ifTrue ht room wt set0,by decide,frame0,?_,?_⟩ <;>
      simp [Finsupp.update_apply,negTop ht]
  · by_cases hb : 0 < u 63
    · refine ⟨_,_,Steps.ifFalse ht room wt (Steps.ifTrue hb room wb set0),
        by decide,frame0.update control 1,?_,?_⟩ <;>
        simp [Finsupp.update_apply,show (62 : ℕ) ≠ ctl by decide,negBottom hb]
    · have inside := (cross_test q R).mp ⟨top ▸ ht,bottom ▸ hb⟩
      refine ⟨_,_,Steps.ifFalse ht room wt (Steps.ifFalse hb room wb (lit 1 (Or.inr rfl))),
        by decide,(frame1.update control 1).update control 1,?_,?_⟩ <;>
        simp [Finsupp.update_apply,show (62 : ℕ) ≠ ctl by decide,inside]

/-- Both boundary equalities are covered. The lower face is included and
the upper face is excluded by the positive test of the difference plus one. -/
theorem face_path {w : Window} {m : Memory} {q R : ℚ} {B : ℕ}
    (x : Rational.Pair m 10 q) (y : Rational.Pair m 57 R)
    (xw : Rational.Width q B) (yw : Rational.Width R B)
    (room : ctl < w.hi) (fit : 2*B+2 ≤ (w.env 0).width) :
    ∃ v k, Steps w faceCode m v k ∧ k ≤ 15 ∧ SameOutside faceWrites m v ∧
      (v 62 = 1 ↔ -R ≤ q ∧ q < R) ∧ (v 62 = 0 ∨ v 62 = 1) := by
  obtain ⟨pre,keep,top,bot,wt,wb⟩ := compare_path x y xw yw room fit
  obtain ⟨v,k,go,cost,keep',inside,flag⟩ := test_path room top bot wt wb
  exact ⟨v,8+k,pre.seq go,by omega,keep.trans keep',inside,flag⟩

end LinftySVP.Layered.Main.Impl.Leaf.Geometry
