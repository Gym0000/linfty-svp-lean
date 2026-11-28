import LinftySVP.Layered.Impl.Prime.Intensity

/-! The dimension fields of the configuration, starting at the physical matrix packet.
The precision loop leaves Q in register 80. Its binary size recovers the depth.
The intensity routine bisects the bracket for the least integer square root. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Dimensions
open Algorithm Structured Model Kit Prime.Prepare

private def start : Ops :=
  [.const 3 1,.const 4 2,.const 5 0,.add 6 0 3,.load 6 6]

private def finish : Ops := [.const 95 3,.sub 94 94 95]

def code : Text :=
  .seq (block start) (.seq precision (.seq intensity (.seq (Prime.Prepare.sizeOf 80 94) (block finish))))

def writes : Finset ℕ :=
  {3,4,5,6} ∪ precisionCells ∪ intensityCells ∪ sizeCells 94 ∪ {94,95}

def fuel (n : ℕ) := 220*(n+computedDepth n+h n+1)+180

structure Result (n : ℕ) (m : Memory) : Prop where
  depth : m 94 = treeDepth n
  nodes : m 80 = Q n
  precision : m 8 = h n
  intensity : m 85 = N n

private theorem start_path (a : Input) {w : Window} {m : Memory}
    (base : m 0 = w.ptr) (dim : m (w.ptr+1) = a.n) (room : w.ptr+1 < w.hi)
    (word : bits (a.n : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock start m
    Steps w (block start) m u 5 ∧ SameOutside ({3,4,5,6} : Finset ℕ) m u ∧
      u 3 = 1 ∧ u 4 = 2 ∧ u 5 = 0 ∧ u 6 = a.n := by
  have low := w.above
  have pw : addressBits (w.ptr+1) ≤ (w.env 0).width :=
    (cast_bits_le room.le).trans (by simp [Window.env]; omega)
  have addr : addressBits w.ptr ≤ (w.env 0).width := (cast_bits_le (Nat.le_succ w.ptr)).trans pw
  have aw : addressBits a.n ≤ (w.env 0).width := word
  have small : bits (2 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have w0 : bits (0 : ℤ) = 0 := rfl
  have keyW : bits ((w.ptr : ℤ)+1) = addressBits (w.ptr+1) := by rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; rfl
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_⟩
  · simp (disch := omega) [start,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,ite_eq_right,base,(by omega),keyW,dim,small,pw,w0,w1]
    omega
  · simp [start,writesIn,Named.Op.lower,bank,Op.writeAddress]
  · simp [start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,(by omega),dim,
      show w.ptr+1 ≠ 3 by omega,show w.ptr+1 ≠ 4 by omega,show w.ptr+1 ≠ 5 by omega,show w.ptr+1 ≠ 6 by omega]

private theorem finish_path {w : Window} {m : Memory} (n : ℕ)
    (len : m 94 = (computedDepth n+3 : ℕ)) (room : 256 < w.hi)
    (width : bits ((computedDepth n+3 : ℕ) : ℤ) ≤ (w.env 0).width) :
    Steps w (block finish) m (evalBlock finish m) 2 ∧
      SameOutside ({94,95} : Finset ℕ) m (evalBlock finish m) ∧
      evalBlock finish m 94 = treeDepth n := by
  have three : bits (3 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  push_cast at width
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_⟩
  · simp [finish,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,len,three,width]; omega
  · simp [finish,writesIn,Named.Op.lower,bank,Op.writeAddress]
  · simp [finish,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,len,treeDepth_eq]

theorem path (a : Input) {w : Window} {m : Memory} (fit : stdWidth a ≤ w.width)
    (base : m 0 = w.ptr) (dim : m (w.ptr+1) = a.n) (space : w.ptr+1 < w.hi) :
    ∃ u k, Steps w code m u k ∧ k ≤ fuel a.n ∧ SameOutside writes m u ∧ Result a.n u := by
  have low := w.above
  have room : 256 < w.hi := by omega
  have D := depth_fits a fit
  have I := intensity_fits a fit
  obtain ⟨first,f0,h1,h2,h0,hn⟩ := start_path a base dim space (I _ (by simp))
  let b := evalBlock start m
  obtain ⟨c,j1,p1,k1,f1,ch,cq⟩ := precision_path a.n a.valid.1 b room D hn h0 h1 h2
  obtain ⟨d,j2,p2,k2,f2,_,dn⟩ := intensity_path a.n c room I ((f1 6 (by decide)).trans hn) ch
    ((f1 5 (by decide)).trans h0) ((f1 3 (by decide)).trans h1) ((f1 4 (by decide)).trans h2)
  have dq := (f2 80 (by decide)).trans cq
  have wQ : bits (Q a.n : ℤ) ≤ (w.env 0).width := D.1 (computedDepth a.n) le_rfl (nodes _) (by simp)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  obtain ⟨e,j3,p3,k3,f3,sq⟩ := size_path (80:Fin 256) (94:Fin 256) (by decide) (by decide) (by decide)
    room two d ((f2 5 (by decide)).trans ((f1 5 (by decide)).trans h0))
    ((f2 3 (by decide)).trans ((f1 3 (by decide)).trans h1))
    ((f2 4 (by decide)).trans ((f1 4 (by decide)).trans h2)) (dq ▸ wQ)
  have sz : (d 80).natAbs.size = computedDepth a.n+3 := by
    rw [dq,Int.natAbs_natCast,Q,Nat.size_pow]
  rw [show (80:Fin 256).val = 80 by decide,sz] at sq k3
  have small : bits ((computedDepth a.n+3 : ℕ) : ℤ) ≤ (w.env 0).width := by
    have szQ : (Q a.n).size = computedDepth a.n+3 := by rw [Q,Nat.size_pow]
    change (Q a.n).size ≤ _ at wQ
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := computedDepth a.n+3))).trans (szQ ▸ wQ)
  obtain ⟨last,f4,depth⟩ := finish_path a.n sq room small
  refine ⟨_,_,first.seq (p1.seq (p2.seq (p3.seq last))),?_,
    ((((f0.mono (by decide : _ ⊆ writes)).trans (f1.mono (by decide))).trans
      (f2.mono (by decide))).trans (f3.mono (by decide))).trans (f4.mono (by decide)),
    depth,(f4 80 (by decide)).trans ((f3 80 (by decide)).trans dq),
    (f4 8 (by decide)).trans ((f3 8 (by decide)).trans ((f2 8 (by decide)).trans ch)),
    (f4 85 (by decide)).trans ((f3 85 (by decide)).trans dn)⟩
  unfold fuel
  omega

end LinftySVP.Layered.Main.Impl.Parameters.Dimensions
