import LinftySVP.Layered.Enumeration.Impl.Amplify.CountLoops

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit

set_option linter.unusedSimpArgs false

def dimensionOps : Ops := [.const 6 1, .add 5 0 6, .load 5 5]

theorem dimension_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hi : w.ptr+1 < (p.window a).hi) (base : m 0 = w.ptr)
    (dim : m (w.ptr+1) = a.n) :
    let u := evalBlock dimensionOps m
    Steps (p.window a) (block dimensionOps) m u 3 ∧
      SameOutside counterWrites m u ∧ u 5 = a.n ∧ u 6 = 1 := by
  let W := p.window a
  change w.ptr+1 < W.hi at hi
  have above := w.above
  have wp : addressBits w.ptr ≤ (W.env 0).width := addr_word (by omega : w.ptr ≤ W.hi)
  have wn : addressBits a.n ≤ (W.env 0).width := counter_width (p := p) (a := a) (by omega : a.n ≤ _)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := addr_word (by omega : 1 ≤ W.hi)
  have sum : (w.ptr : ℤ)+1 = (w.ptr+1 : ℕ) := by omega
  have n5 : w.ptr+1 ≠ 5 := by omega
  have n6 : w.ptr+1 ≠ 6 := by omega
  let ls : List Main.Impl.Merge.Signed.Line :=
    [.lit 6 1,.add 5 0 6 w.ptr 1,.load 5 5 (w.ptr+1) a.n]
  have valid : Main.Impl.Merge.Signed.valid W counterWrites ls m := by
    simp only [ls,counterWrites,Main.Impl.Merge.Signed.valid,Main.Impl.Merge.Signed.Line.allowed,
      Main.Impl.Merge.Signed.Line.dest,Main.Impl.Merge.Signed.Line.put,Main.Impl.Merge.Signed.Line.value,
      Finsupp.update_apply,Layered.Refines.Arithmetic.eval,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,base,dim,sum,n5,n6,wp,w1,wn,hi]
    simp
    omega
  obtain ⟨safe,writes,value⟩ := Main.Impl.Merge.Signed.trace (by omega : 256 < W.hi) valid
  change evalBlock dimensionOps m = _ at value
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_⟩
  rw [value]
  simp [ls,Main.Impl.Merge.Signed.replay,Main.Impl.Merge.Signed.Line.put,
    Main.Impl.Merge.Signed.Line.dest,Main.Impl.Merge.Signed.Line.value,Finsupp.update_apply]

theorem count_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hi : w.ptr+1 < (p.window a).hi)
    (base : m 0 = w.ptr) (dim : m (w.ptr+1) = a.n) :
    ∃ u, Steps (p.window a) countText m u 4 ∧
      SameOutside counterWrites m u ∧ u 4 = (a.n + 1 : ℕ) := by
  let W := p.window a
  change w.ptr+1 < W.hi at hi
  have above := w.above
  obtain ⟨h,fh,n,one⟩ := dimension_path hi base dim
  let u := evalBlock dimensionOps m
  change u 5 = a.n at n
  change u 6 = 1 at one
  let op : Named.Op (Fin 256) := .add 4 5 6
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := addr_word (by omega : 1 ≤ W.hi)
  have wn : addressBits a.n ≤ (W.env 0).width := counter_width (p := p) (a := a) (by omega : a.n ≤ _)
  have safe : safeOp W u (op.lower Main.bank 0) := by
    simp [op,safeOp,Named.Op.lower,Main.bank,Op.instruction,memoryAddresses,operands,n,one,w1,wn]
    omega
  have run := Steps.atom op (by intro d hd; cases hd) safe
  refine ⟨u.update 4 (a.n+1 : ℕ),?_,fh.update (by simp [counterWrites]) _,by simp⟩
  have atom : Steps W (.atom op) u (u.update 4 (a.n+1 : ℕ)) 1 := by
    simpa [op,Named.Op.lower,Main.bank,Op.eval,n,one] using run
  exact h.seq atom

end LinftySVP.Layered.Enumeration.Impl.Amplify
