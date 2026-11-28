import LinftySVP.Layered.Impl.Leaf.ParameterMath
import LinftySVP.Implementation.T23ComputedDepthMath

/-! Compute the first reaching depth while retaining the two products
needed for the leaf's radius and the exact Q used by the attempt budget. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.Depth

open Algorithm Structured Model Kit
open Implementation.T23ComputedDepth (left right left_succ right_succ before_iff valueWidth value_width power_bits depth_width)
open Parameters (widthNum widthDen)

set_option maxHeartbeats 1200000

private def init : Ops :=
  [.const 89 1,.const 87 19,.const 88 20,.const 92 16,
   .mul 90 27 27,.mul 83 90 27,.add 82 83 89,
   .mul 90 90 90,.mul 90 90 90,.add 91 27 89,
   .mul 81 92 90,.mul 81 81 91,
   .const 84 4,.const 93 2,.const 85 0,.sub 86 81 82]
private def body : Ops :=
  [.mul 81 81 87,.mul 82 82 88,.mul 83 83 87,.mul 84 84 93,.add 85 85 89,.sub 86 81 82]

def code : Text := .seq (block init) (.whilePos 86 (block body))
def writes : Finset ℕ := insert ctl (Finset.Icc 81 93)

structure Cursor (n j : ℕ) (m : Memory) : Prop where
  l : m 81 = left n j
  α : m 82 = widthNum n j
  β : m 83 = widthDen n j
  nodes : m 84 = ((2 : ℕ)^(j+2) : ℕ)
  index : m 85 = j
  test : m 86 = (left n j : ℤ) - right n j
  c19 : m 87 = 19
  c20 : m 88 = 20
  c1 : m 89 = 1
  c2 : m 93 = 2

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "depth_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    init,body,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Icc,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem value_bound {n j B : ℕ} (wn : bits (n : ℤ) ≤ B)
    (hj : j ≤ computedDepth n) :
    bits (left n j : ℤ) ≤ valueWidth n B ∧
    bits (widthNum n j : ℤ) ≤ valueWidth n B ∧
    bits (widthDen n j : ℤ) ≤ valueWidth n B ∧
    bits ((2^(j+2) : ℕ) : ℤ) ≤ valueWidth n B ∧
    bits (j : ℤ) ≤ valueWidth n B := by
  obtain ⟨wl,wr⟩ := value_width n B j wn hj
  have wb : widthDen n j ≤ widthNum n j := by
    unfold widthDen widthNum
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by decide) _)
  have two : bits ((2^(j+2) : ℕ) : ℤ) ≤ 1+(j+2)*2 := by
    push_cast
    exact power_bits 2 2 (j+2) (by decide)
  have db := hj.trans (computedDepth_le_searchBound n)
  exact ⟨wl,wr,(cast_bits_le wb).trans wr,two.trans (by unfold valueWidth; omega),
    (cast_bits_le hj).trans (depth_width n B)⟩

private theorem init_path {w : Window} {m : Memory} {n B : ℕ}
    (dim : m 27 = n) (word : bits (n : ℤ) ≤ B)
    (room : ctl < w.hi) (fit : valueWidth n B+1 ≤ (w.env 0).width) :
    let u := evalBlock init m
    Steps w (block init) m u 16 ∧ SameOutside writes m u ∧ Cursor n 0 u := by
  have bankRoom : 256 < w.hi := room
  have available : 100+10*B ≤ (w.env 0).width := by unfold valueWidth at fit; omega
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits 2 ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have w4 : bits 4 ≤ (w.env 0).width := address_word (by omega : 4 ≤ w.hi)
  have w16 : bits 16 ≤ (w.env 0).width := address_word (by omega : 16 ≤ w.hi)
  have w19 : bits 19 ≤ (w.env 0).width := address_word (by omega : 19 ≤ w.hi)
  have w20 : bits 20 ≤ (w.env 0).width := address_word (by omega : 20 ≤ w.hi)
  have p2 : (n : ℤ)*(n : ℤ)=(n : ℤ)^2 := by ring
  have p3 : (n : ℤ)^2*(n : ℤ)=(n : ℤ)^3 := by ring
  have p4 : (n : ℤ)^2*(n : ℤ)^2=(n : ℤ)^4 := by ring
  have p8 : (n : ℤ)^4*(n : ℤ)^4=(n : ℤ)^8 := by ring
  have n2 := power_bits (n : ℤ) B 2 word
  have n3 := power_bits (n : ℤ) B 3 word
  have n4 := power_bits (n : ℤ) B 4 word
  have n8 := power_bits (n : ℤ) B 8 word
  have n1 : bits ((n : ℤ)+1) ≤ B+2 := by
    exact Random.bits_add_le _ _ (word.trans (by omega)) (by change 1 ≤ B+1; omega)
  have wL := Random.bits_mul_le (16 : ℤ) ((n : ℤ)^8)
  have wl := (value_bound word (Nat.zero_le (computedDepth n))).1
  have wR := (value_bound word (Nat.zero_le (computedDepth n))).2.1
  have le : (left n 0 : ℤ) = 16*(n : ℤ)^8*((n : ℤ)+1) := by simp [left]
  have ri : (widthNum n 0 : ℤ) = (n : ℤ)^3+1 := by simp [widthNum]
  have re : (right n 0 : ℤ) = (n : ℤ)^3+1 := ri
  have be : (widthDen n 0 : ℤ) = (n : ℤ)^3 := by simp [widthDen]
  have ds : m 27 = (n : ℤ) := dim
  have s16 : bits (16 : ℤ) = 5 := by decide
  have safe : safeBlock w init m := by
    rw [le] at wl
    rw [ri] at wR
    depth_eval
  refine ⟨Steps.block _ safe,evalBlock_frame (by unfold writes; depth_eval),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    depth_eval

private theorem body_path {w : Window} {m : Memory} {n B j : ℕ}
    (cur : Cursor n j m) (word : bits (n : ℤ) ≤ B)
    (hj : j+1 ≤ computedDepth n)
    (room : ctl < w.hi) (fit : valueWidth n B+1 ≤ (w.env 0).width) :
    let u := evalBlock body m
    Steps w (block body) m u 6 ∧ SameOutside writes m u ∧ Cursor n (j+1) (u.update ctl 1) := by
  have bankRoom : 256 < w.hi := room
  obtain ⟨l,an,bn,q,jm,test,c19,c20,c1,c2⟩ := cur
  obtain ⟨wa,wb,wc,wd,we⟩ := value_bound word (show j ≤ computedDepth n by omega)
  obtain ⟨wa',wb',_,_,_⟩ := value_bound word hj
  have ln : (left n j : ℤ)*19 = left n (j+1) := by simp [left_succ]
  have rn : (widthNum n j : ℤ)*20 = widthNum n (j+1) := by simp [widthNum,pow_succ,mul_assoc]
  have bn' : (widthDen n j : ℤ)*19 = widthDen n (j+1) := by simp [widthDen,pow_succ,mul_assoc]
  have qn : (((2^(j+2) : ℕ) : ℤ)*2) = ((2^(j+1+2) : ℕ) : ℤ) := by
    rw [show j+1+2 = j+2+1 by omega,pow_succ,Nat.cast_mul]; rfl
  have en : (j : ℤ)+1 = (j+1 : ℕ) := by omega
  have rn' : (right n (j+1) : ℤ) = widthNum n (j+1) := rfl
  have w1 : bits 1 ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits 2 ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have w19 : bits 19 ≤ (w.env 0).width := address_word (by omega : 19 ≤ w.hi)
  refine ⟨Steps.block _ (by depth_eval),evalBlock_frame (by unfold writes; depth_eval),
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;> depth_eval

private theorem loop_path {w : Window} {n B : ℕ} (word : bits (n : ℤ) ≤ B) (pos : 0 < n)
    (room : ctl < w.hi) (fit : valueWidth n B+1 ≤ (w.env 0).width)
    (leftCount : ℕ) {j : ℕ} {m : Memory} (cur : Cursor n j m) (ends : j+leftCount = computedDepth n) :
    ∃ u, Steps w (.whilePos 86 (block body)) m u (9*leftCount+3) ∧
      SameOutside writes m u ∧ Cursor n (computedDepth n) u := by
  have control : ctl ∈ writes := Finset.mem_insert_self _ _
  have cell : ctl = 256 := rfl
  have condition (j : ℕ) (m : Memory) (cursor : Cursor n j m) :
      0 < m 86 ↔ j < computedDepth n := by
    rw [cursor.test,sub_pos,before_iff n j pos]
    norm_cast
  have test_width (j : ℕ) (m : Memory) (cursor : Cursor n j m) (hj : j ≤ computedDepth n) :
      bits (m 86) ≤ (w.env 0).width := by
    obtain ⟨wl,wr,_,_,_⟩ := value_bound word hj
    rw [cursor.test]
    exact (Random.bits_sub_le _ _ wl wr).trans fit
  induction leftCount generalizing j m with
  | zero =>
    have je : j = computedDepth n := by omega
    have no : ¬0 < m 86 := fun h => by have := (condition _ _ cur).mp h; omega
    refine ⟨_,Steps.whileDone no room (test_width _ _ cur (by omega)),(SameOutside.refl _ _).update control 1,?_⟩
    rw [← je]
    obtain ⟨a,b,c,d,e,f,g,h,i,k⟩ := cur
    exact ⟨by simpa [Finsupp.update_apply,cell] using a,by simpa [Finsupp.update_apply,cell] using b,
      by simpa [Finsupp.update_apply,cell] using c,by simpa [Finsupp.update_apply,cell] using d,
      by simpa [Finsupp.update_apply,cell] using e,by simpa [Finsupp.update_apply,cell] using f,
      by simpa [Finsupp.update_apply,cell] using g,by simpa [Finsupp.update_apply,cell] using h,
      by simpa [Finsupp.update_apply,cell] using i,by simpa [Finsupp.update_apply,cell] using k⟩
  | succ leftCount ih =>
    obtain ⟨step,frame,one⟩ := body_path cur word (by omega) room fit
    obtain ⟨u,rest,keep,out⟩ := ih one (by omega)
    have on := (condition _ _ cur).mpr (by omega)
    exact ⟨u,by
      rw [show 9*(leftCount+1)+3 = 1+6+2+(9*leftCount+3) by omega]
      exact Steps.whileMore on room (test_width _ _ cur (by omega)) step rest,
      (frame.update control 1).trans keep,out⟩

theorem path {w : Window} {m : Memory} {n B : ℕ} (dim : m 27 = n)
    (word : bits (n : ℤ) ≤ B) (pos : 0 < n)
    (room : ctl < w.hi) (fit : valueWidth n B+1 ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (19+9*treeDepth n) ∧ SameOutside writes m u ∧
      Cursor n (treeDepth n) u ∧ u 84 = (Q n : ℕ) := by
  obtain ⟨init,frame,cur⟩ := init_path dim word room fit
  obtain ⟨u,loop,keep,out⟩ := loop_path word pos room fit (computedDepth n) cur (by omega)
  rw [treeDepth_eq]
  refine ⟨u,?_,frame.trans keep,out,out.nodes⟩
  rw [show 19+9*computedDepth n = 16+(9*computedDepth n+3) by omega]
  exact init.seq loop

end LinftySVP.Layered.Main.Impl.Leaf.Depth
