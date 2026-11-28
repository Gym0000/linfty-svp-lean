import LinftySVP.Layered.Impl.Grid.Coefficients
import LinftySVP.Layered.Impl.Grid.Call

namespace LinftySVP.Layered.Main.Impl.Grid.MatrixCore
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
open private Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.KernelRegs.mk Candidate.IntegerPreimage.KernelRegs.one
  Candidate.IntegerPreimage.KernelRegs.zero Candidate.IntegerPreimage.KernelRegs.dim
  Candidate.IntegerPreimage.KernelRegs.matrix Candidate.IntegerPreimage.KernelRegs.vector
  Candidate.IntegerPreimage.KernelRegs.gram Candidate.IntegerPreimage.KernelRegs.normal
  Candidate.IntegerPreimage.KernelRegs.adj Candidate.IntegerPreimage.KernelRegs.product
  Candidate.IntegerPreimage.KernelRegs.square from LinftySVP.Layered.Impl.Candidate
open private GramRun.keep_headers from LinftySVP.Layered.Impl.Grid.GramRun

def code : Text := .seq (block Machine.layout) (.seq Gram.clearBasis (.seq Gram.products (block Machine.factors)))
def fuel (n : ℕ) := Machine.layout.length+(19*(n*n)+11+(GramRun.steps n+5))
def writes (b n : ℕ) := Workspace.writes ∪ (Clear.writes b n ∪ (GramRun.writes b n ∪ Coefficients.factorWrites))

structure Input {r a} (j : Call r a) (w : Window) (m : Memory) : Prop where
  packet : PacketData w j.payload m
  fields : Headers.Fields (a := a) (mode := j.mode) (d := j.data) w m
  one : m 9=1
  zero : m 10=0
  num : m 186=j.data.delta.num
  den : m 185=j.data.delta.den

structure Result {r a} (j : Call r a) (w : Window) (m : Memory) : Prop extends Input j w m where
  gram : m 45=GramRun.gramAddr (j.base w) a.n
  basis : m 196=(j.arrays w).basis
  coeff : m 199=(j.arrays w).coeff
  digits : m 193=(j.arrays w).digits
  floors : m 194=(j.arrays w).floors
  sums : m 195=(j.arrays w).sums
  clear : m 188=Coefficients.clearScale j.data
  signed : m 189=Coefficients.signed j.data a.valid.1
  factor : m 190=Coefficients.scalar j.data a.valid.1
  divisor : m 191=Coefficients.divisor j.data a.valid.1
  original : Products.matrixAt m (j.arrays w).basis (Prime.Prepare.integers j.data.gamma.basis)
  table : Products.matrixAt m (GramRun.gramAddr (j.base w) a.n) (Coefficients.table j.data)

theorem price {a : Main.Input} {w : Window} {b : ℕ} (fit : stdWidth a ≤ w.width)
    (small : b ≤ Gamma.Preparation.width a) (L : ℕ) : Gamma.Charge.unit w b L ≤ w.unit L := by
  have le : Gamma.Charge.unit w b L ≤ Gamma.Charge.unit w (Gamma.Preparation.width a) L :=
    Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) 2) _
  have positive := Gamma.Preparation.scale_ge a
  have h := Gamma.Billing.body_fee a fit (k := 1) (by have := Nat.one_le_pow 2 _ (show 1 ≤ Gamma.Preparation.scale a by omega); omega) L
  exact le.trans (by simpa using h)

private theorem common_frame {b n : ℕ} (hi : 257 ≤ b) (i : ℕ)
    (bound : i < b) (hw : i ∉ Workspace.writes) (x : i ≤ 48 ∨ i=50 ∨ 110 ≤ i ∧ i≠189 ∧ i≠256)
    (scalar : i∉Coefficients.factorWrites) : i∉writes b n := by
  simp [writes,Clear.writes,GramRun.writes,GramRun.gramAddr,hw,scalar] 
  change _ at x
  by_cases q : i=49 <;> simp_all [Workspace.writes]
  all_goals unfold Candidate.IntegerPreimage.gramAddr <;> omega

private theorem input_keep {r a} {j : Call r a} {w : Window} {m u : Memory} (s : Input j w m)
    (fr : SameOutside (writes (j.base w) a.n) m u) : Input j w u := by
  let b := j.base w
  have B : w.ptr+j.payload.length+1=b := rfl
  have high := w.above
  have keep (i : ℕ) (h : i < b) (own : i ∉ Workspace.writes)
      (x : i ≤ 48 ∨ i=50 ∨ 110 ≤ i ∧ i≠189 ∧ i≠256) (o : i∉Coefficients.factorWrites) :=
    fr i (common_frame (by omega) i h own x o)
  have bank (i : ℕ) (h : i ≤ 187) (ow : i∉Workspace.writes) (g : i ≤ 48 ∨ 110 ≤ i) :=
    keep i (by omega) ow (by omega) (by simp [Coefficients.factorWrites]; omega)
  have heap (i : ℕ) (h : 256 < i) (l : i < b) := keep i l (by simp [Workspace.writes]; omega)
    (by omega) (by simp [Coefficients.factorWrites]; omega)
  have old := s.packet
  have hp : PacketData w j.payload u :=
    ⟨(bank 0 (by decide) (by decide) (by decide)).trans old.base,(bank 1 (by decide) (by decide) (by decide)).trans old.brkReg,
      (bank 2 (by decide) (by decide) (by decide)).trans old.top,(heap 257 (by decide) (by omega)).trans old.brk,
      old.room,(heap w.ptr (by omega) (by omega)).trans old.head,fun i il => (heap _ (by omega) (by omega)).trans (old.word i il)⟩
  have st := s.fields
  have f : Headers.Fields (a := a) (mode := j.mode) (d := j.data) w u :=
    ⟨(bank 174 (by decide) (by decide) (by decide)).trans st.attempts,(bank 175 (by decide) (by decide) (by decide)).trans st.zero,
      (bank 176 (by decide) (by decide) (by decide)).trans st.one,(bank 177 (by decide) (by decide) (by decide)).trans st.two,
      (bank 178 (by decide) (by decide) (by decide)).trans st.dim,(bank 179 (by decide) (by decide) (by decide)).trans st.square,
      (bank 180 (by decide) (by decide) (by decide)).trans st.modeWord,(bank 181 (by decide) (by decide) (by decide)).trans st.original,
      (bank 182 (by decide) (by decide) (by decide)).trans st.modulus,(bank 183 (by decide) (by decide) (by decide)).trans st.reduced,
      (bank 184 (by decide) (by decide) (by decide)).trans st.scale,(bank 187 (by decide) (by decide) (by decide)).trans st.start⟩
  exact ⟨hp,f,(bank 9 (by decide) (by decide) (by decide)).trans s.one,(bank 10 (by decide) (by decide) (by decide)).trans s.zero,
    (bank 186 (by decide) (by decide) (by decide)).trans s.num,(bank 185 (by decide) (by decide) (by decide)).trans s.den⟩

private theorem kernel_keep {n b m t} (r : GramRun.Headers n b m) (hi : 257 ≤ b)
    (fr : SameOutside (Clear.writes b n) m t) : GramRun.Headers n b t := by
  have keep (i : ℕ) (lo : i ≤ 50) (ne : i≠49) := fr i (by simp [Clear.writes]; omega)
  rcases r with ⟨one,zero,dim,mat,vec,gram,normal,adj,product,square⟩
  apply Candidate.IntegerPreimage.KernelRegs.mk
  all_goals first
    | exact (keep _ (by decide) (by decide)).trans one
    | exact (keep _ (by decide) (by decide)).trans zero
    | exact (keep _ (by decide) (by decide)).trans dim
    | exact (keep _ (by decide) (by decide)).trans mat
    | exact (keep _ (by decide) (by decide)).trans vec
    | exact (keep _ (by decide) (by decide)).trans gram
    | exact (keep _ (by decide) (by decide)).trans normal
    | exact (keep _ (by decide) (by decide)).trans adj
    | exact (keep _ (by decide) (by decide)).trans product
    | exact (keep _ (by decide) (by decide)).trans square

theorem run {r : Reduction} {a : Main.Input} (j : Call r a) (w : Window)
    (fit : sized w a j.levels j.payload) (m : Memory) (state : Input j w m) :
    ∃ u k, Steps w code m u k ∧ k ≤ fuel a.n ∧ SameOutside (writes (j.base w) a.n) m u ∧ Result j w u := by
  let b := j.base w
  let n := a.n
  let T := payloadBits a
  let C := Prime.Prepare.integers j.data.gamma.basis
  let src := Layout.matrixBase w n
  have size := Layout.room (show 1 ≤ j.levels by unfold Call.levels; cases j.mode <;> decide) fit
  change b+4*(n*n)+5*n ≤ w.hi at size
  have pEnd : w.ptr+j.payload.length+1=b := rfl
  have above := w.above
  have bpos : 257 ≤ b := by omega
  have ns := a.valid.1
  have bnd := j.width
  have envelope := (Bounds.budget_fits a).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  have fits := Gamma.Preparation.width_fits a fit.2
  have wide : Bounds.budget n T ≤ (w.env 0).width := envelope.trans fits
  have ⟨rawW,sgW,_,_,_⟩ := Bounds.sizes n T
  have limit := (Headers.geometry state.packet).1
  change src+2*n*n+2 ≤ b at limit
  have srcHigh : 257 ≤ src := by unfold src Layout.matrixBase Layout.gammaBase; omega
  have head := state.fields
  obtain ⟨allocate,fa,st⟩ := Workspace.run (B := 0) bpos size (by omega : src ≤ b) head.start head.dim head.square
    head.reduced head.zero head.one head.two
  let z := evalBlock Machine.layout m
  have data : Layout.Read z src (Gamma.InputSize.fractionWords j.data.gamma.basis) := by
    intro k hk
    exact (fa _ (by simp [Workspace.writes]; omega)).trans ((Layout.read a.B j.data state.packet).basis k hk)
  obtain ⟨v,i,clear,ci,fc,scale,matrix⟩ := Clear.run (w := w) (n := n) (p := src) (q := b) (T := T) j.data.gamma.basis st.fromPairs
    (Candidate.IntegerPreimage.KernelRegs.square st.kernel) (Candidate.IntegerPreimage.KernelRegs.matrix st.kernel)
    (Candidate.IntegerPreimage.KernelRegs.one st.kernel) (Candidate.IntegerPreimage.KernelRegs.zero st.kernel)
    st.two st.initial srcHigh (by rw [Nat.mul_assoc 2 n n] at limit; omega) (by omega) data
    (fun i j => ⟨bnd.num i j,bnd.den i j⟩) (rawW.trans wide)
  have regs := kernel_keep st.kernel bpos fc
  obtain ⟨t,l,gram,gl,fg,mat,sg⟩ := GramRun.run C ns bpos (by change b+4*(n*n)+2*n ≤ w.hi; omega)
    regs matrix (Bounds.clear_width bnd).2 (sgW.trans wide)
  have cg := GramRun.keep_headers regs fg bpos
  have preserved (i : ℕ) (h : i < 257) (cl : i∉Clear.writes b n) (gr : i∉GramRun.writes b n) :=
    (fg i gr).trans (fc i cl)
  have scalar (i : ℕ) (low : 110 ≤ i) (high : i ≤ 199) (neq : i≠189) :=
    preserved i (by omega) (by simp [Clear.writes]; omega)
      (by simp [GramRun.writes,GramRun.gramAddr,Candidate.IntegerPreimage.gramAddr]; omega)
  have a0 := (scalar 175 (by decide) (by decide) (by decide)).trans ((fa 175 (by decide)).trans head.zero)
  have mn := (scalar 186 (by decide) (by decide) (by decide)).trans ((fa 186 (by decide)).trans state.num)
  have md := (scalar 185 (by decide) (by decide) (by decide)).trans ((fa 185 (by decide)).trans state.den)
  have sc := (fg 49 (by simp [GramRun.writes,GramRun.gramAddr,Candidate.IntegerPreimage.gramAddr]; omega)).trans scale
  obtain ⟨prices,ff,scale',co,div⟩ := Coefficients.factors_run j.data ns bnd (by omega) wide a0 sc mn md sg
  have whole : SameOutside (writes b n) m (evalBlock Machine.factors t) :=
    (fa.mono Finset.subset_union_left).trans ((fc.mono (Finset.subset_union_left.trans Finset.subset_union_right)).trans
      ((fg.mono (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))).trans
        (ff.mono (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))))
  have hiReg (i : ℕ) (lo : 193 ≤ i) (upper : i ≤ 199) := (ff i (by simp [Coefficients.factorWrites]; omega)).trans
    (scalar i (by omega) upper (by omega))
  refine ⟨_,_,(allocate.toSteps (price fit.2 (Nat.zero_le _))).seq
    (clear.seq (gram.seq (prices.toSteps (price fit.2 envelope)))),?_,whole,input_keep state whole,?_,
    (hiReg 196 (by decide) (by decide)).trans st.first,(hiReg 199 (by decide) (by decide)).trans st.coeff,
    (hiReg 193 (by decide) (by decide)).trans st.digits,(hiReg 194 (by decide) (by decide)).trans st.floors,
    (hiReg 195 (by decide) (by decide)).trans st.sums,scale',(ff 189 (by decide)).trans sg,co,div,?_,?_⟩
  · change i ≤ 19*(a.n*a.n)+11 at ci
    change l ≤ GramRun.steps a.n at gl
    unfold fuel
    omega
  · exact (ff 45 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.gram cg)
  · intro i j
    have idx := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt); rw [Nat.succ_mul] at idx
    change i.val*n+n ≤ n*n at idx
    have jj : j.val < n := j.isLt
    change (evalBlock Machine.factors t) (b+i.val*n+j.val)=_
    exact (ff _ (by simp [Coefficients.factorWrites]; omega)).trans
      ((fg _ (by
        change b+i.val*n+j.val ∉ GramRun.writes b n
        simp [GramRun.writes,GramRun.gramAddr,Candidate.IntegerPreimage.gramAddr]; omega)).trans (matrix i j))
  · intro i j
    exact (ff _ (by simp [Coefficients.factorWrites,GramRun.gramAddr,Candidate.IntegerPreimage.gramAddr]; omega)).trans (mat i j)

end LinftySVP.Layered.Main.Impl.Grid.MatrixCore
