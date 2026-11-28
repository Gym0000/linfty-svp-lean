import LinftySVP.Layered.Impl.Parameters.EndpointSamples

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Structured Model Kit ReduceBasis Preprocess.Radius
set_option backward.isDefEq.respectTransparency true

def restoreWrites : Finset ℕ := {0,1,2,9,10,12,215,218,219,220,221}
structure Start (a : Input) (w : Window) (m : Memory) : Prop where
  base : m 0 = w.ptr
  dim : m 221 = a.n
  inverse : m 220 = InverseInput.output w a.n

private def constants : Ops := [.const 0 258,.const 1 257,.const 9 1,.const 10 0,.const 12 2,
  .add 215 0 9,.load 221 215]
private def locate : Ops := [.mul 219 221 221,.mul 218 219 12,.add 215 0 12,.add 218 215 218,.load 2 218]
private def pointer : Ops := [.const 220 3,.mul 220 219 220,.add 220 218 220,.const 218 6,.add 220 220 218]

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "restore_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    constants,locate,pointer,restoreWrites,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false,ite_eq_right,ite_eq_left,add_zero, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem init {w : Window} {m : Memory} {n : ℕ} (dim : m 259 = n)
    (wn : bits (n : ℤ) ≤ (w.env 0).width) (space : 260 ≤ w.hi) :
    let u := evalBlock constants m
    safeBlock w constants m ∧ SameOutside ({0,1,9,10,12,215,221} : Finset ℕ) m u ∧
      u 0 = 258 ∧ u 1 = 257 ∧ u 12 = 2 ∧ u 221 = n := by
  have small (z : ℤ) (h : bits z ≤ 9) : bits z ≤ (w.env 0).width :=
    h.trans (addressWidth (w := w) (x := 260) space)
  have w0 := small 0 (by decide); have w1 := small 1 (by decide); have w2 := small 2 (by decide)
  have w257 := small 257 (by decide); have w258 := small 258 (by decide); have w259 := small 259 (by decide)
  have a : (258 : ℤ)+1 = 259 := rfl
  have ii : (259 : ℤ).toNat = 259 := rfl
  clear small
  refine ⟨by restore_eval,evalBlock_frame (ops := constants) (by restore_eval),?_,?_,?_,?_⟩ <;> restore_eval

private theorem slab {w : Window} {m : Memory} (n sp : ℕ) (defSp : sp = 260+2*(n*n))
    (dim : m 221 = n) (two : m 12 = 2) (base : m 0 = 258) (top : m sp = w.hi)
    (space : sp < w.hi) :
    let u := evalBlock locate m
    safeBlock w locate m ∧ SameOutside ({219,218,215,2} : Finset ℕ) m u ∧
      u 219 = (n*n : ℕ) ∧ u 218 = sp ∧ u 2 = w.hi := by
  have ns := Nat.le_mul_self n
  have wn := addressWidth (w := w) (x := n) (by omega)
  have wSq := addressWidth (w := w) (x := n*n) (by omega)
  have wDb := addressWidth (w := w) (x := 2*(n*n)) (by omega)
  have wTop := addressWidth (w := w) (x := w.hi) le_rfl
  have wSp := addressWidth (w := w) space.le
  have w258 : bits 258 ≤ (w.env 0).width := addressWidth (by omega : 258 ≤ w.hi)
  have w260 : bits 260 ≤ (w.env 0).width := addressWidth (by omega : 260 ≤ w.hi)
  have w2 : bits 2 ≤ (w.env 0).width := addressWidth (by omega : 2 ≤ w.hi)
  have sq' : (n : ℤ)*n = (n*n : ℕ) := (Nat.cast_mul ..).symm
  have db : ((n*n : ℕ) : ℤ)*2 = (2*(n*n) : ℕ) := by push_cast; ring
  have a260 : (258 : ℤ)+2 = 260 := rfl
  have addr : (260 : ℤ)+(2*(n*n) : ℕ) = sp := by rw [defSp]; push_cast; rfl
  clear defSp
  refine ⟨by restore_eval,evalBlock_frame (ops := locate) (by restore_eval),?_,?_,?_⟩ <;> restore_eval

private theorem endPtr {w : Window} {m : Memory} (k sp : ℕ) (square : m 219 = k) (base : m 218 = sp)
    (space : sp+6+3*k ≤ w.hi) (lo : 257 < sp) :
    let u := evalBlock pointer m
    safeBlock w pointer m ∧ SameOutside ({218,220} : Finset ℕ) m u ∧ u 220 = (sp+6+3*k : ℕ) := by
  have wsk := addressWidth (w := w) (x := k) (by omega)
  have ws := addressWidth (w := w) (x := sp) (by omega)
  have wt := addressWidth (w := w) (x := 3*k) (by omega)
  have wa := addressWidth (w := w) (x := sp+3*k) (by omega)
  have w3 : bits 3 ≤ (w.env 0).width := addressWidth (by omega : 3 ≤ w.hi)
  have w6 : bits 6 ≤ (w.env 0).width := addressWidth (by omega : 6 ≤ w.hi)
  have t : (k : ℤ)*3 = (3*k : ℕ) := by push_cast; ring
  have a : (sp : ℤ)+(3*k : ℕ) = (sp+3*k : ℕ) := (Nat.cast_add ..).symm
  exact ⟨by restore_eval,evalBlock_frame (ops := pointer) (by restore_eval),by restore_eval⟩

theorem restore_path (a : Input) {m : Memory} (ready : InverseMatrix.Result a (rootWindow a) m) :
    let w := rootWindow a
    let u := evalBlock restore m
    Steps w (block restore) m u 17 ∧ SameOutside restoreWrites m u ∧
      Start a w u ∧ u 1 = 257 ∧ u 2 = w.hi := by
  let w := rootWindow a
  let sp := InverseInput.spill w a.n
  have h := root_space a
  change sp+6+3*(a.n*a.n)+2*(a.n*a.n)+2*a.n+4 ≤ w.hi at h
  have eq : sp = 260+2*(a.n*a.n) := rfl
  have dim : m 259 = a.n := ready.matrix 0 (by simp [wordsB])
  obtain ⟨s1,f1,base,brk,two,n⟩ := init (w := w) dim (addressWidth (by omega : a.n ≤ w.hi)) (by omega)
  have saved := (f1 sp (by simp; omega)).trans ready.top
  obtain ⟨s2,f2,sq,ptr,hi⟩ := slab (w := w) a.n sp eq n two base saved (by omega)
  obtain ⟨s3,f3,out⟩ := endPtr (w := w) _ _ sq ptr (by omega) (by omega)
  have structural : restore = constants++(locate++pointer) := rfl
  have safe : safeBlock w restore m := by
    rw [structural]
    exact Prime.Prepare.Bird.safe_append _ _ s1 (Prime.Prepare.Bird.safe_append _ _ s2 s3)
  refine ⟨Steps.block restore safe,?_⟩
  rw [structural,Prime.Prepare.Bird.eval_append,Prime.Prepare.Bird.eval_append]
  exact ⟨((f1.mono (by decide : _ ⊆ restoreWrites)).trans (f2.mono (by decide))).trans (f3.mono (by decide)),
    ⟨(f3 0 (by decide)).trans ((f2 0 (by decide)).trans base),
      (f3 221 (by decide)).trans ((f2 221 (by decide)).trans n),out⟩,
    (f3 1 (by decide)).trans ((f2 1 (by decide)).trans brk),(f3 2 (by decide)).trans hi⟩

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
