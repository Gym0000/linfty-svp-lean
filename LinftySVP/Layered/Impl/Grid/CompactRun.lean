import LinftySVP.Layered.Impl.Grid.Compact

/-! Actual deterministic execution at the compact placement with the data
width of the integer kernels. This supplies the reference side of the
charged simulation for the caller's register bank and heap. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Compact
open Algorithm Structured Model Kit
open private MatrixCore.kernel_keep from LinftySVP.Layered.Impl.Grid.MatrixCore
open private Candidate.IntegerPreimage.KernelRegs.one Candidate.IntegerPreimage.KernelRegs.zero
  Candidate.IntegerPreimage.KernelRegs.matrix Candidate.IntegerPreimage.KernelRegs.square
  Candidate.IntegerPreimage.gramAddr from LinftySVP.Layered.Impl.Candidate

private theorem price {r a} (j : Call r a) (B : ℕ) (small : B ≤ Bounds.budget a.n (payloadBits a)) (L : ℕ) :
    Gamma.Charge.unit (window j) B L ≤ (window j).unit L := by
  have room : B+1 ≤ ((window j).env L).width := by change _ ≤ (Bounds.budget _ _+2)+_+2; omega
  have sq := Nat.pow_le_pow_left room 2
  unfold Gamma.Charge.unit Window.unit Layered.price
  nlinarith

theorem run {r a} (j : Call r a) (w : Window) (m : Memory) (state : MatrixCore.Input j w m) :
    ∃ u k, Steps (window j) MatrixCore.code (memory j w m) u k ∧ k ≤ MatrixCore.fuel a.n := by
  let b := start j
  let n := a.n
  let T := payloadBits a
  let src := Layout.matrixBase (window j) n
  let low := memory j w m
  let C := Prime.Prepare.integers j.data.gamma.basis
  have bpos : 257 ≤ b := by unfold b start; omega
  have size : b+4*(n*n)+5*n ≤ (window j).hi := le_rfl
  have limit : src+2*n*n+2 ≤ b := geometry j w m state
  have srcHigh : 257 ≤ src := by unfold src Layout.matrixBase Layout.gammaBase window; dsimp; omega
  have ns := a.valid.1
  have bnd := j.width
  have wide : Bounds.budget n T ≤ ((window j).env 0).width := by change _ ≤ (Bounds.budget n T+2)+_+2; omega
  have ⟨rawW,sgW,_,_,_⟩ := Bounds.sizes n T
  have cw : T+(n*n)*T+1 ≤ ((window j).env 0).width := rawW.trans wide
  have read (i : ℕ) (i1 : i < 257) (i2 : i ≠ 183) (i3 : i ≠ 187) : low i=m i := reg j w m i i1 i2 i3
  have zero := (read 175 (by decide) (by decide) (by decide)).trans state.fields.zero
  have one := (read 176 (by decide) (by decide) (by decide)).trans state.fields.one
  have two := (read 177 (by decide) (by decide) (by decide)).trans state.fields.two
  have dim := (read 178 (by decide) (by decide) (by decide)).trans state.fields.dim
  have sq := (read 179 (by decide) (by decide) (by decide)).trans state.fields.square
  obtain ⟨allocate,fa,st⟩ := Workspace.run (B := 0) bpos size (by omega : src ≤ b)
    (scratch j w m) dim sq (source j w m) zero one two
  let z := evalBlock Machine.layout low
  have stored : Layout.Read z src (Gamma.InputSize.fractionWords j.data.gamma.basis) := by
    intro i hi; exact (fa _ (by simp [Workspace.writes]; omega)).trans (data j w m state i hi)
  obtain ⟨v,i,clear,ci,fc,scale,matrix⟩ := Clear.run (w := window j) (n := n) (p := src) (q := b) (T := T)
    j.data.gamma.basis st.fromPairs (Candidate.IntegerPreimage.KernelRegs.square st.kernel)
    (Candidate.IntegerPreimage.KernelRegs.matrix st.kernel) (Candidate.IntegerPreimage.KernelRegs.one st.kernel)
    (Candidate.IntegerPreimage.KernelRegs.zero st.kernel) st.two st.initial srcHigh
    (by rw [Nat.mul_assoc 2 n n] at limit; omega) (by omega) stored (fun x y => ⟨bnd.num x y,bnd.den x y⟩) cw
  have regs := MatrixCore.kernel_keep st.kernel bpos fc
  obtain ⟨t,l,gram,gl,fg,_,sg⟩ := GramRun.run C ns bpos (by change b+4*(n*n)+2*n ≤ (window j).hi; omega)
    regs matrix (Bounds.clear_width bnd).2 (sgW.trans wide)
  have kept (i : ℕ) (lo : 110 ≤ i) (hi : i ≤ 187) (write : i ∉ Workspace.writes) :=
    (fg i (by simp [GramRun.writes,GramRun.gramAddr,Candidate.IntegerPreimage.gramAddr]; omega)).trans
      ((fc i (by simp [Clear.writes]; omega)).trans (fa i write))
  have a0 := (kept 175 (by decide) (by decide) (by decide)).trans zero
  have mn := (kept 186 (by decide) (by decide) (by decide)).trans ((read 186 (by decide) (by decide) (by decide)).trans state.num)
  have md := (kept 185 (by decide) (by decide) (by decide)).trans ((read 185 (by decide) (by decide) (by decide)).trans state.den)
  have sc := (fg 49 (by simp [GramRun.writes,GramRun.gramAddr,Candidate.IntegerPreimage.gramAddr]; omega)).trans scale
  obtain ⟨factors,_,_⟩ := Coefficients.factors_run j.data ns bnd (by omega) wide a0 sc mn md sg
  refine ⟨_,_,(allocate.toSteps (price j 0 (Nat.zero_le _))).seq
    (clear.seq (gram.seq (factors.toSteps (price j _ le_rfl)))),?_⟩
  change i ≤ 19*(a.n*a.n)+11 at ci
  change l ≤ GramRun.steps a.n at gl
  unfold MatrixCore.fuel
  omega

end LinftySVP.Layered.Main.Impl.Grid.Compact
