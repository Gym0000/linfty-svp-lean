import LinftySVP.Layered.Impl.Leaf.Geometry
import LinftySVP.Layered.Impl.Leaf.Model
import LinftySVP.Layered.Impl.Prime.Power

/-! Integer formulas for the leaf parameters. The scale cancels from the
ratio used for the proposal count and the retention probability. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Parameters

open Algorithm Structured Model Kit ReduceBasis

def widthNum (n j : ℕ) := (n^3+1)*20^j
def widthDen (n j : ℕ) := n^3*19^j
def padding (n : ℕ) := 8*n^3*(n+1)
def paddedNum (n j : ℕ) := widthNum n j+padding n*widthDen n j

def countNum (n j : ℕ) := N n * paddedNum n j ^ n
def countDen (n j : ℕ) := widthNum n j ^ n

theorem width_eq (n j : ℕ) (ell : ℚ) (hn : 0 < n) :
    rationalWidth n ell j = (widthNum n j : ℚ)/widthDen n j*ell := by
  unfold rationalWidth rationalEta widthNum widthDen
  push_cast
  rw [div_pow]
  field_simp

theorem padded_eq (n j : ℕ) (ell : ℚ) (hn : 0 < n) :
    rationalWidth n ell j+fmax n ell = (paddedNum n j : ℚ)/widthDen n j*ell := by
  have den : (widthDen n j : ℚ) ≠ 0 := by
    unfold widthDen
    exact_mod_cast (show 0 < n^3*19^j by positivity).ne'
  rw [width_eq n j ell hn,fmax_default]
  simp only [paddedNum,Nat.cast_add,Nat.cast_mul,padding,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem proposals_ratio {n : ℕ} (d : GridData n) (hn : 0 < n) (he : 0 < d.ell) :
    proposals d = (countNum n (treeDepth n) : ℚ)/countDen n (treeDepth n) := by
  let j := treeDepth n
  have hn' : (widthNum n j : ℚ) ≠ 0 := by
    exact_mod_cast (show 0 < widthNum n j by unfold widthNum; positivity).ne'
  have hd' : (widthDen n j : ℚ) ≠ 0 := by
    exact_mod_cast (show 0 < widthDen n j by unfold widthDen; positivity).ne'
  have rat : (rationalWidth n d.ell j+fmax n d.ell)/rationalWidth n d.ell j =
      (paddedNum n j : ℚ)/widthNum n j := by
    rw [padded_eq n j d.ell hn,width_eq n j d.ell hn]
    field_simp
  change (N n : ℚ)*((rationalWidth n d.ell j+fmax n d.ell)/rationalWidth n d.ell j)^n =
    (countNum n j : ℚ)/countDen n j
  rw [rat,div_pow]
  simp [countNum,countDen,mul_div_assoc]

def halfNum {n : ℕ} (d : GridData n) :=
  d.ell.num * (paddedNum n (treeDepth n) : ℤ) * d.delta.den

def halfDen {n : ℕ} (d : GridData n) :=
  (widthDen n (treeDepth n) : ℤ) * d.ell.den * d.delta.num

theorem half_ratio {n : ℕ} (d : GridData n) (hn : 0 < n) (hd : 0 < d.delta) :
    (radius d+fmax n d.ell)/d.delta = (halfNum d : ℚ)/halfDen d := by
  unfold radius
  rw [padded_eq n _ _ hn]
  conv_lhs => rw [← Rat.num_div_den d.ell,← Rat.num_div_den d.delta]
  simp only [halfNum,halfDen,Int.cast_mul,Int.cast_natCast]
  field_simp

theorem halfDen_pos {n : ℕ} (d : GridData n) (hn : 0 < n) (hd : 0 < d.delta) :
    0 < halfDen d := by
  have beta : 0 < widthDen n (treeDepth n) := by unfold widthDen; positivity
  have dm := Rat.num_pos.mpr hd
  unfold halfDen
  positivity

theorem retention_ratio {n : ℕ} (d : GridData n) (hn : 0 < n) (he : 0 < d.ell) :
    retention d = (countNum n (treeDepth n) : ℚ)/(countDen n (treeDepth n)*(⌈proposals d⌉₊) : ℕ) := by
  unfold retention
  conv_lhs => rw [proposals_ratio d hn he]
  rw [div_div,Nat.cast_mul,← proposals_ratio d hn he]

private def ceilOps : Ops := [.const 65 0,.sub 66 65 20,.ediv 66 66 21,.sub 66 65 66]
def ceilCode : Text := block ceilOps
def ceilWrites : Finset ℕ := {65,66}

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "ceil_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    ceilOps,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,ite_true,ite_false,zero_sub, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

theorem ceil_of_ratio (p q : ℤ) (positive : 0 < q) :
    ⌈(p : ℚ)/q⌉ = -((-p)/q) := by
  let d := q.toNat
  have h : (d : ℤ) = q := Int.toNat_of_nonneg positive.le
  have h' : (d : ℚ) = (q : ℚ) := by exact_mod_cast h
  rw [← h',← h,Rat.ceil_intCast_div_natCast]

/-- Signed ceiling of the pair in 20/21. No normalization is needed before
the division, and no assumption is made on the initial scratch words. -/
theorem ceil_path {w : Window} {m : Memory} {p q : ℤ} {B : ℕ}
    (hp : m 20 = p) (hq : m 21 = q) (pos : 0 < q)
    (wp : bits p ≤ B) (wq : bits q ≤ B)
    (room : ctl < w.hi) (fit : B+1 ≤ (w.env 0).width) :
    let u := evalBlock ceilOps m
    Steps w ceilCode m u 4 ∧ SameOutside ceilWrites m u ∧
      u 66 = ⌈(p : ℚ)/q⌉ ∧ bits (u 66) ≤ B+1 := by
  have bankRoom : 256 < w.hi := room
  have z : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have wp' : bits (-p) ≤ B := by
    simpa only [bits,FasterSVP.RAM.bits,Int.natAbs_neg] using wp
  have qd : bits ((-p)/q) ≤ B+1 := by
    exact (Implementation.bits_ediv_le _ _).trans (by omega)
  have wn : bits (-((-p)/q)) ≤ B+1 := by
    simpa only [bits,FasterSVP.RAM.bits,Int.natAbs_neg] using qd
  have out : evalBlock ceilOps m 66 = -((-p)/q) := by ceil_eval
  refine ⟨Steps.block _ (by ceil_eval),evalBlock_frame (by unfold ceilWrites; ceil_eval),?_,out ▸ wn⟩
  rw [out,ceil_of_ratio _ _ pos]

end LinftySVP.Layered.Main.Impl.Leaf.Parameters
