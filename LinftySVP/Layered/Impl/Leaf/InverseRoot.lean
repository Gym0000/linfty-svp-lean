import LinftySVP.Layered.Impl.Leaf.InputScalars
import LinftySVP.Layered.Impl.Leaf.InverseBounds
import LinftySVP.Layered.Impl.Leaf.InverseTable

/-! Compute the rational inverse from the frozen reduced-basis packet:
clear denominators, compute the original signed determinant, then fill
the canonical inverse cache. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InverseRoot

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open InversePass (Workspace)
open Prime.Prepare.Bird (passMax outerRegs workSet)

private def init : Ops := [.const 4 2,.mul 166 27 27,.const 167 3,.mul 166 166 167,
  .const 167 6,.add 166 166 167,.add 167 25 166]
private def latch : Ops := [.add 159 63 5]

def setup : Text :=
  .seq InverseSource.code (.seq (block init) (.seq InverseCopy.code (.seq SignedDet.code (block latch))))
def code : Text := .seq leafStart (.seq Wire.addresses (.seq setup InverseTable.code))

def WorkspaceAt {a : Input} (w : Window) (p : Request a .leaf)
    (fit : sized w a p.levels p.payload) : Workspace w a.n := by
  cases p with
  | leaf d c =>
    let base := w.ptr+(Request.leaf d c : Request a .leaf).payload.length+1
    have lo := w.above
    have len := Wire.size a d c
    have pads := packet_capacity a.n a.S
    unfold packetPadding at pads
    have enough : 6+5*(a.n*a.n) ≤ page a.n a.S := by omega
    have available := fit.1
    change base+5*page a.n a.S ≤ w.hi at available
    apply Workspace.mk (Wire.basis w a.n) base (base+6+3*(a.n*a.n))
    · unfold Wire.basis
      omega
    · unfold Wire.basis base
      omega
    · rfl
    · omega

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "inverse_root_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    init,latch,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem init_path {w : Window} {m : Memory} {p n : ℕ}
    (dim : m 27 = n) (base : m 25 = p) (low : 257 < p) (cap : p+6+3*(n*n) ≤ w.hi) :
    let u := evalBlock init m
    Steps w (block init) m u 7 ∧ SameOutside {4,166,167} m u ∧
      u 4 = 2 ∧ u 167 = (p+6+3*(n*n) : ℕ) := by
  have nw' := Nat.le_mul_self n
  have nw := address_word (w := w) (addr := n) (by omega)
  have pw := address_word (w := w) (addr := p) (by omega)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have w3 : bits (3 : ℤ) ≤ (w.env 0).width := address_word (by omega : 3 ≤ w.hi)
  have w6 : bits (6 : ℤ) ≤ (w.env 0).width := address_word (by omega : 6 ≤ w.hi)
  have mul : (n : ℤ)*n = (n*n : ℕ) := by push_cast; rfl
  have a : ((n*n : ℕ) : ℤ)*3 = (3*(n*n) : ℕ) := by push_cast; ring
  have b : ((3*(n*n) : ℕ) : ℤ)+6 = (3*(n*n)+6 : ℕ) := by omega
  have c : (p : ℤ)+(3*(n*n)+6 : ℕ) = (p+6+3*(n*n) : ℕ) := by omega
  have e2 := address_word (w := w) (addr := n*n) (by omega)
  have e3 := address_word (w := w) (addr := 3*(n*n)) (by omega)
  have e4 := address_word (w := w) (addr := 3*(n*n)+6) (by omega)
  refine ⟨Steps.block _ (by inverse_root_eval),evalBlock_frame (by inverse_root_eval),?_,?_⟩ <;>
    inverse_root_eval

private theorem latch_path {w : Window} {m : Memory} {d : ℤ}
    (val : m 63 = d) (zero : m 5 = 0) (width : bits d ≤ (w.env 0).width) (room : 256 < w.hi) :
    let u := evalBlock latch m
    Steps w (block latch) m u 1 ∧ SameOutside {159} m u ∧ u 159 = d := by
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨Steps.block _ (by inverse_root_eval),evalBlock_frame (by inverse_root_eval),?_⟩
  inverse_root_eval

def setupBound (n : ℕ) (A : RationalBasis n) :=
  44+57*(n*n)+5*scanCost (entries A)+(n-1)*(passMax n+3)

end LinftySVP.Layered.Main.Impl.Leaf.InverseRoot
