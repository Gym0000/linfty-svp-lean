import LinftySVP.Layered.Impl.Grid.Headers
import LinftySVP.Layered.Impl.Grid.GramRun
import LinftySVP.Layered.Impl.Grid.Vectors

namespace LinftySVP.Layered.Main.Impl.Grid.Workspace
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
open private Candidate.IntegerPreimage.KernelRegs.mk Candidate.IntegerPreimage.gramAddr
  Candidate.IntegerPreimage.normalAddr Candidate.IntegerPreimage.adjAddr Candidate.IntegerPreimage.productAddr
  Candidate.IntegerPreimage.areaEnd from LinftySVP.Layered.Impl.Candidate

def bases (b n : ℕ) : Vectors.Bases :=
  ⟨b,GramRun.productAddr b n,GramRun.top b n,GramRun.top b n+n,GramRun.top b n+n+n⟩

theorem room {w : Window} {b n : ℕ} (hi : 257 ≤ b) (cap : b+4*(n*n)+5*n ≤ w.hi) :
    Vectors.Room w n (bases b n) := by
  constructor <;> simp only [bases,GramRun.productAddr,Candidate.IntegerPreimage.productAddr,GramRun.top,
    Candidate.IntegerPreimage.areaEnd] <;> omega

def writes : Finset ℕ := {4,5,6,7,43,44,45,46,47,48,49,50,51,193,194,195,196,199}
structure State (b n src : ℕ) (m : Memory) : Prop where
  kernel : GramRun.Headers n b m
  two : m 6=2
  fromPairs : m 51=src
  initial : m 49=1
  first : m 196=b
  coeff : m 199=(bases b n).coeff
  digits : m 193=(bases b n).digits
  floors : m 194=(bases b n).floors
  sums : m 195=(bases b n).sums

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
local macro "lay_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [Machine.move,Machine.layout,safeBlock,safeOp,
    Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,writesIn,evalBlock,Named.Op.lower,addr,
    Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,ite_eq_right,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem result {m : Memory} {b n p : ℕ}
    (mem : m 187=b) (dim : m 178=n) (square : m 179=(n*n:ℕ)) (src : m 183=p)
    (z : m 175=0) (one : m 176=1) (two : m 177=2) :
    State b n p (evalBlock Machine.layout m) := by
  let y := evalBlock Machine.layout m
  have regs : GramRun.Headers n b y := by
    apply Candidate.IntegerPreimage.KernelRegs.mk
    all_goals simp [y,Machine.move,Machine.layout,evalBlock,Named.Op.lower,addr,Op.eval,Finsupp.update_apply,
      mem,dim,square,z,one,two,Candidate.IntegerPreimage.gramAddr,Candidate.IntegerPreimage.normalAddr,
      Candidate.IntegerPreimage.productAddr,Candidate.IntegerPreimage.adjAddr]
    all_goals ring
  refine ⟨regs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [bases,GramRun.productAddr,GramRun.top,Candidate.IntegerPreimage.productAddr,
    Candidate.IntegerPreimage.areaEnd,Machine.move,Machine.layout,evalBlock,Named.Op.lower,addr,
    Op.eval,Finsupp.update_apply,mem,dim,square,src,z,one,two] <;> ring

theorem run {w : Window} {m : Memory} {B b n p : ℕ}
    (high : 257 ≤ b) (cap : b+4*(n*n)+5*n ≤ w.hi) (low : p ≤ b)
    (mem : m 187=b) (dim : m 178=n) (square : m 179=(n*n:ℕ)) (src : m 183=p)
    (z : m 175=0) (one : m 176=1) (two : m 177=2) :
    let u := evalBlock Machine.layout m
    Gamma.Charge.Steps w B (block Machine.layout) m u Machine.layout.length ∧
      SameOutside writes m u ∧ State b n p u := by
  let N := n*n
  have sq : m 179=(N:ℤ) := square
  have cap' : b+4*N+5*n ≤ w.hi := cap
  have word (a : ℕ) (ha : a ≤ w.hi) : bits (a:ℤ) ≤ (w.env 0).width := addressWidth ha
  have bW : addressBits b ≤ (w.env 0).width := word _ (by omega)
  have nW : addressBits n ≤ (w.env 0).width := word _ (by omega)
  have NW : addressBits N ≤ (w.env 0).width := word _ (by omega)
  have sW : addressBits p ≤ (w.env 0).width := word _ (by omega)
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := word 1 (by omega)
  have w2 : bits (2:ℤ) ≤ (w.env 0).width := word 2 (by omega)
  have a1 := word (b+N) (by omega)
  have a2 := word (b+N+n) (by omega)
  have a3 := word (b+N+n+N) (by omega)
  have a4 := word (b+N+n+N+n) (by omega)
  have a5 := word (b+N+n+N+n+N) (by omega)
  have a6 := word (b+N+n+N+n+N+N) (by omega)
  have a7 := word (b+N+n+N+n+N+N+n) (by omega)
  push_cast at a1 a2 a3 a4 a5 a6 a7
  have safe : safeBlock w Machine.layout m := by
    clear square
    lay_eval
  refine ⟨Gamma.Charge.Steps.block _ safe ?_,evalBlock_frame ?_,result mem dim square src z one two⟩
  · simp [Machine.layout,Machine.move,Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,Named.Op.lower,Op.instruction]
  · simp [Machine.layout,Machine.move,writesIn,writes,Named.Op.lower,Op.writeAddress,addr]

end LinftySVP.Layered.Main.Impl.Grid.Workspace
