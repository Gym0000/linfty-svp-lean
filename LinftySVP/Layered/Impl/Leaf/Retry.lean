import LinftySVP.Layered.Impl.Leaf.InputSize
import LinftySVP.Layered.Impl.Prime.Original

/-! The retry cap uses the original encoded input size and the same checked
dimension arithmetic as the prime and list components. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.Retry

open Algorithm Structured Model Kit Prime.Prepare
open Implementation.ClosureThreshold (attempts_eq calls)
open private retries_fit window_word from LinftySVP.Layered.Impl.Prime.Original

private def stage : Ops :=
  [.const 3 1,.const 4 2,.const 5 0,.add 6 27 5,.add 7 172 5,.const 10 0]
private def finish : Ops := [.add 32 32 6,.const 81 20,.add 32 32 81,.add 74 85 5]

def code : Text := .seq InputSize.code (.seq (block stage)
  (.seq precision (.seq intensity (.seq (sequence Budget.callPieces) (block finish)))))

def writes : Finset ℕ := InputSize.writes ∪ {3,4,5,6,7,10} ∪ precisionCells ∪
  intensityCells ∪ Budget.cells ∪ {32,74,81}

def stepBound (a : Input) :=
  25+5*a.n.size+36*(a.n*a.n)+5*a.S+6+
  (7*computedDepth a.n+5*h a.n+160)+200*(a.n+h a.n+1)+
  (9*(8*h a.n).size+5*Nat.clog 2 (calls a.n a.S)+250)+4

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "retry_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    stage,finish,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,Finset.mem_singleton,
    ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private structure Header (m : Memory) (n S : ℕ) : Prop where
  one : m 3 = 1
  two : m 4 = 2
  zero : m 5 = 0
  dim : m 6 = n
  size : m 7 = S
  endpoint : m 10 = 0

private theorem Header.keep {m u : Memory} {n S : ℕ} {f : Finset ℕ} (x : Header m n S)
    (h : SameOutside f m u) (disj : Disjoint f ({3,4,5,6,7,10} : Finset ℕ)) : Header u n S := by
  have no (r : ℕ) (h : r ∈ ({3,4,5,6,7,10} : Finset ℕ)) : r ∉ f :=
    fun clash => Finset.disjoint_left.mp disj clash h
  exact ⟨(h _ (no 3 (by decide))).trans x.one,(h _ (no 4 (by decide))).trans x.two,
    (h _ (no 5 (by decide))).trans x.zero,(h _ (no 6 (by decide))).trans x.dim,
    (h _ (no 7 (by decide))).trans x.size,(h _ (no 10 (by decide))).trans x.endpoint⟩

private theorem stage_path {w : Window} {m : Memory} {n S : ℕ}
    (dim : m 27 = n) (size : m 172 = S) (room : 256 < w.hi)
    (nw : bits (n : ℤ) ≤ (w.env 0).width) (sw : bits (S : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock stage m
    Steps w (block stage) m u 6 ∧ SameOutside {3,4,5,6,7,10} m u ∧ Header u n S := by
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  refine ⟨Steps.block _ (by retry_eval),evalBlock_frame (by retry_eval),⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
    retry_eval

private theorem finish_path {w : Window} {m : Memory} {n R T : ℕ}
    (cfg : Header m n R) (log : m 32 = T) (intensity : m 85 = N n) (room : 256 < w.hi)
    (charge : bits ((T+n+20 : ℕ) : ℤ) ≤ (w.env 0).width) (nw : bits (N n : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock finish m
    Steps w (block finish) m u 4 ∧ SameOutside {32,74,81} m u ∧
      u 32 = (T+n+20 : ℕ) ∧ u 74 = N n := by
  have part (v : ℕ) (le : v ≤ T+n+20) : bits (v : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le le).trans charge
  have t := part T (by omega)
  have nW := part n (by omega)
  have sum : bits ((T : ℤ)+n) ≤ (w.env 0).width := by exact_mod_cast part (T+n) (by omega)
  have w20 : bits (20 : ℤ) ≤ (w.env 0).width := address_word (by omega : 20 ≤ w.hi)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have dim := cfg.dim
  have zero := cfg.zero
  refine ⟨Steps.block _ (by retry_eval),evalBlock_frame (by retry_eval),?_,?_⟩
  · simp only [Nat.cast_add,Nat.cast_ofNat]; retry_eval
  · retry_eval

private theorem fits {w : Window} (a : Input) (width : stdWidth a ≤ w.width) :
    payloadBits a ≤ (w.env 0).width ∧ bits (attempts a.n a.S : ℤ) ≤ (w.env 0).width := by
  exact ⟨(payload_fits_word a).trans (width.trans (window_word w)),retries_fit a w width⟩

end LinftySVP.Layered.Main.Impl.Leaf.Retry
