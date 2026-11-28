import LinftySVP.Layered.Impl.Leaf.InverseEntry

/-! Row-major publication of a canonical rational entry in the inverse cache. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.MatrixStore

open Algorithm Structured Kit ReduceBasis
open Prime.Prepare.Bird (offset_lt)

private def pointer : Ops :=
  [.mul 172 169 27,.add 172 172 168,.add 172 172 172,.add 172 167 172,.add 173 172 3]
private def store : Ops := [.store 172 10,.store 173 11]
def code : Text := .seq (block pointer) (block store)
def writes (p : ℕ) : Finset ℕ := {172,173,p,p+1}

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "store_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    pointer,store,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem pointer_path {w : Window} {m : Memory} {n b : ℕ} (i j : Fin n)
    (dim : m 27 = n) (base : m 167 = b) (r : m 169 = i.val) (c : m 168 = j.val) (one : m 3 = 1)
    (lo : 257 < b) (hi : b+2*(n*n) ≤ w.hi) :
    let p := b+2*(i.val*n+j.val)
    let v := evalBlock pointer m
    Steps w (block pointer) m v 5 ∧ SameOutside {172,173} m v ∧
      v 172 = p ∧ v 173 = (p+1 : ℕ) := by
  dsimp only
  let p := b+2*(i.val*n+j.val)
  have inx := offset_lt i.isLt j.isLt
  have hi' : p+1 < w.hi := by dsimp [p]; omega
  have point (t : ℕ) (h : t ≤ w.hi) : bits (t : ℤ) ≤ (w.env 0).width := address_word h
  have n' := Nat.le_mul_self n
  have wn := point n (by omega)
  have wi := point i.val (by omega)
  have wj := point j.val (by omega)
  have wb := point b (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := point 1 (by omega)
  have mul : (i.val : ℤ)*n = (i.val*n : ℕ) := by push_cast; rfl
  have addJ : ((i.val*n : ℕ) : ℤ)+j.val = (i.val*n+j.val : ℕ) := (Nat.cast_add _ _).symm
  have twice : ((i.val*n+j.val : ℕ) : ℤ)+(i.val*n+j.val : ℕ) = (2*(i.val*n+j.val) : ℕ) := by
    push_cast
    ring
  have addB : (b : ℤ)+(2*(i.val*n+j.val) : ℕ) = p := (Nat.cast_add _ _).symm
  have add1 : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have w0 := point (i.val*n) (by omega)
  refine ⟨Steps.block _ (by store_eval),evalBlock_frame (by store_eval),?_,?_⟩ <;> store_eval

private theorem store_path {w : Window} {m : Memory} {p B : ℕ} {q : ℚ}
    (ptr : m 172 = p) (nd : m 173 = (p+1 : ℕ)) (rep : Rational.Pair m 10 q)
    (words : Rational.Width q B) (lo : 257 < p) (hi : p+1 < w.hi) (fit : B ≤ (w.env 0).width) :
    let v := evalBlock store m
    Steps w (block store) m v 2 ∧ SameOutside (writes p) m v ∧ Rational.Pair v p q := by
  have w0 := address_word (w := w) (addr := p) (by omega)
  have w1 := address_word hi.le
  have n (i : ℕ) (hi : i < 258) : i ≠ p := by omega
  have m' (i : ℕ) (hi : i < 258) : p ≠ i := by omega
  have pn := rep.num
  have pd : m 11 = _ := rep.den
  have wn := words.num
  have wd := words.den
  refine ⟨Steps.block _ (by store_eval),evalBlock_frame (by unfold writes; store_eval <;> tauto),⟨?_,?_⟩⟩ <;>
    store_eval

theorem path {w : Window} {m : Memory} {n b B : ℕ} {q : ℚ} (i j : Fin n)
    (dim : m 27 = n) (base : m 167 = b) (r : m 169 = i.val) (c : m 168 = j.val) (one : m 3 = 1)
    (rep : Rational.Pair m 10 q) (words : Rational.Width q B)
    (lo : 257 < b) (hi : b+2*(n*n) ≤ w.hi) (fit : B ≤ (w.env 0).width) :
    let p := b+2*(i.val*n+j.val)
    ∃ u, Steps w code m u 7 ∧ SameOutside (writes p) m u ∧ Rational.Pair u p q := by
  obtain ⟨seek,keep,num,den⟩ := pointer_path i j dim base r c one lo hi
  have ix := offset_lt i.isLt j.isLt
  have data : Rational.Pair (evalBlock pointer m) 10 q :=
    ⟨(keep 10 (by decide)).trans rep.num,(keep 11 (by decide)).trans rep.den⟩
  obtain ⟨last,touched,out⟩ := store_path num den data words (by omega) (by omega) fit
  have first : ({172,173} : Finset ℕ) ⊆ writes (b+2*(i.val*n+j.val)) := by
    intro i h
    simp [writes] at h ⊢
    tauto
  exact ⟨_,seek.seq last,(keep.mono first).trans touched,out⟩

end LinftySVP.Layered.Main.Impl.Leaf.MatrixStore
