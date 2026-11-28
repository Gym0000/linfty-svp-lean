import LinftySVP.Layered.Impl.Leaf.Displacement

/-! Inverse-basis rounding and forward projection use row-major views of
the same workspace. Both passes use the physical vector cursor. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Rows

open Algorithm Structured Model Kit ReduceBasis GeometryLayout
open private storeOps store_path from LinftySVP.Layered.Impl.Leaf.Projection

set_option maxRecDepth 8192

inductive Mode | inverse | forward

def Mode.matrix {w n} (mode : Mode) (x : Layout w n) :=
  match mode with | .inverse => x.inverse | .forward => x.basis
def Mode.input {w n} (mode : Mode) (x : Layout w n) :=
  match mode with | .inverse => x.proposal | .forward => x.coeff
def Mode.output {w n} (mode : Mode) (x : Layout w n) :=
  match mode with | .inverse => x.coeff | .forward => x.proposal

private def Mode.matrixReg : Mode → Fin 256 | .inverse => 182 | .forward => 183
private def Mode.inputReg : Mode → Fin 256 | .inverse => 180 | .forward => 181
private def Mode.outReg : Mode → Fin 256 | .inverse => 181 | .forward => 180

private def prepare (m : Mode) : Ops :=
  [.mul 185 176 179,.add 90 m.matrixReg 185,.const 91 2,.const 93 2,
   .const 188 0,.add 92 m.inputReg 188,.add 94 27 188,
   .mul 187 176 178,.add 146 m.outReg 187,.add 145 184 187]

private def prepWrites : Finset ℕ := {90,91,92,93,94,145,146,185,187,188}
private def carry : Ops := [.const 189 0,.add 10 55 189,.add 11 56 189]
private def carryWrites : Finset ℕ := {10,11,189}

def Mode.kernel : Mode → Text
  | .inverse => .seq DotProduct.code (.seq Geometry.floorCode (.seq (block carry) (block storeOps)))
  | .forward => Projection.code

def row (m : Mode) : Text := .seq (block (prepare m)) m.kernel
def code (m : Mode) := VectorScan.code (row m)

def dotBits (n B : ℕ) := 1+n*(2*B+1)
def projectedBits (n B : ℕ) := 2*(B+dotBits n B)+1
def Mode.budget (mode : Mode) (n B : ℕ) :=
  match mode with
  | .inverse => 60+20*n+30*dotBits n B
  | .forward => 142+20*n+30*dotBits n B+60*(B+dotBits n B)

def Mode.resultWidth (mode : Mode) (n B : ℕ) :=
  match mode with | .inverse => dotBits n B | .forward => projectedBits n B

def Mode.result (mode : Mode) {n : ℕ} (A : RationalBasis n) (v c : Vec n) : Vec n :=
  match mode with
  | .inverse => fun i => (⌊A i ⬝ᵥ v⌋ : ℤ)
  | .forward => fun i => A i ⬝ᵥ v + c i

variable {w : Window} {n : ℕ}

private theorem locations (mode : Mode) (x : Layout w n) :
    257 < mode.matrix x ∧ mode.matrix x+2*(n*n) ≤ w.hi ∧
    257 < mode.input x ∧ mode.input x+2*n ≤ w.hi ∧
    257 < mode.output x ∧ mode.output x+2*n ≤ w.hi := by
  have := x.basisLow
  have := x.basisEnd
  have := x.centerEnd
  have := x.proposalEnd
  have := x.inverseEnd
  have := x.coeffEnd
  cases mode <;> simp only [Mode.matrix,Mode.input,Mode.output] <;> omega

private theorem prepare_path (mode : Mode) (x : Layout w n) (i : Fin n) {m : Memory}
    (cfg : Params x m) (index : m 176 = i.val) :
    let u := evalBlock (prepare mode) m
    Steps w (block (prepare mode)) m u 10 ∧ SameOutside prepWrites m u ∧
      DotProduct.Header u (matrixRow (mode.matrix x) i) (VectorScan.vec (mode.input x)) ∧
      u 94 = n ∧ u 145 = (x.center+2*i.val : ℕ) ∧ u 146 = ((VectorScan.vec (mode.output x)).atIndex i.val : ℕ) := by
  obtain ⟨ml,mh,vl,vh,ol,oh⟩ := locations mode x
  obtain ⟨cl,_,_,_,dim,_,ch⟩ := words_bounds (x := x)
  have hMat := (matrix_fits ml mh i).1
  have iLt := i.isLt
  have iMul := Nat.mul_le_mul_right n i.isLt.le
  have split : i.val*(2*n) = 2*(i.val*n) := by ring
  let tr : List Merge.Words.Instruction :=
    [.mul 185 176 179 i.val (2*n),.add 90 mode.matrixReg 185 (mode.matrix x) (i.val*(2*n)),
     .lit 91 2,.lit 93 2,.lit 188 0,.add 92 mode.inputReg 188 (mode.input x) 0,.add 94 27 188 n 0,
     .mul 187 176 178 i.val 2,.add 146 mode.outReg 187 (mode.output x) (i.val*2),
     .add 145 184 187 x.center (i.val*2)]
  have eq : tr.map Merge.Words.Instruction.op = prepare mode := rfl
  have valid : Merge.Words.valid w prepWrites tr m := by
    cases mode <;>
      simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
        Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,prepWrites,
        Mode.matrix,Mode.input,Mode.output,Mode.matrixReg,Mode.inputReg,Mode.outReg,index,cfg.stride,
        cfg.inverse,cfg.basis,cfg.proposal,cfg.coeff,cfg.center,cfg.dim,cfg.two,split] <;>
      simp only [Mode.matrix,Mode.input,Mode.output] at * <;> omega
  obtain ⟨safe,fr,mem⟩ := Merge.Words.trace (by (change 256 < w.hi; omega)) valid
  rw [eq] at safe fr mem
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [mem]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,matrixRow,VectorScan.vec,
      DotProduct.View.atIndex,split,Nat.mul_comm] <;> ring

private theorem carry_path {m : Memory} {q : ℚ} {B : ℕ}
    (pair : Rational.Pair m 55 q) (word : Rational.Width q B)
    (width : B ≤ (w.env 0).width) (room : ctl < w.hi) :
    let u := evalBlock carry m
    Steps w (block carry) m u 3 ∧ SameOutside carryWrites m u ∧ Rational.Pair u 10 q := by
  change 256 < w.hi at room
  have num := pair.num
  have den : m 56 = _ := pair.den
  have dw : addressBits q.den ≤ (w.env 0).width := word.den.trans width
  have zero : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w carry m := by
    simp [carry,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,num,den,(word.num.trans width),dw,zero] <;> omega
  have owned : writesIn carryWrites carry m := by
    simp [carry,carryWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ safe,evalBlock_frame owned,⟨by
    simp [carry,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,num],by
    simp [carry,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,den]⟩⟩

private def inverseWrites := DotProduct.writes ∪ Geometry.floorWrites ∪ carryWrites
private def kernelWrites (mode : Mode) (dst : ℕ) :=
  match mode with
  | .inverse => inverseWrites ∪ Projection.storeWrites dst
  | .forward => Projection.writes dst

private theorem inverse_path {m : Memory} {B dst : ℕ} (u v : DotProduct.View)
    (a b : Vec n) (uf : u.fits w n) (vf : v.fits w n)
    (header : DotProduct.Header m u v) (dim : m 94 = n)
    (us : u.stores m a) (vs : v.stores m b)
    (wa : ∀ i, Rational.Width (a i) B) (wb : ∀ i, Rational.Width (b i) B)
    (dest : m 146 = dst) (dl : 257 < dst) (dh : dst+1 < w.hi)
    (nfit : n ≤ w.hi) (width : dotBits n B ≤ (w.env 0).width) :
    ∃ z k, Steps w Mode.inverse.kernel m z k ∧ k ≤ 50+20*n+30*dotBits n B ∧
      SameOutside (inverseWrites ∪ Projection.storeWrites dst) m z ∧
      Rational.Pair z dst (⌊a ⬝ᵥ b⌋ : ℤ) ∧ Rational.Width (⌊a ⬝ᵥ b⌋ : ℤ) (dotBits n B) := by
  have room : ctl < w.hi := by change 256 < w.hi; omega
  obtain ⟨s,k,step,kb,sf,raw,rawWidth⟩ := DotProduct.run u v a b uf vf dim header us vs wa wb nfit room width
  obtain ⟨round,rf,floor⟩ := Geometry.floor_path raw rawWidth room width
  have ofloor : Rational.Width (⌊a ⬝ᵥ b⌋ : ℤ) (dotBits n B) := by
    constructor
    · rw [Rat.num_intCast,Rat.floor_def']
      exact (Implementation.bits_ediv_le _ _).trans rawWidth.num
    · simp only [Rat.den_intCast]
      change 1 ≤ dotBits n B
      unfold dotBits
      omega
  obtain ⟨move,mf,pair⟩ := carry_path floor ofloor width room
  have same := (sf.union_trans rf).union_trans mf
  obtain ⟨store,frame,out⟩ := store_path ((same 146 (by decide)).trans dest) pair ofloor dl dh width
  exact ⟨_,k+(2+(3+4)),step.seq (round.seq (move.seq store)),by
    change k ≤ 41+20*n+30*dotBits n B at kb; omega,same.union_trans frame,out,ofloor⟩

structure Data (mode : Mode) (x : Layout w n) (A : RationalBasis n) (v c : Vec n)
    (r : ℚ) (m : Memory) : Prop where
  params : Params x m
  matrix : ∀ i : Fin n, (matrixRow (mode.matrix x) i).stores m (A i)
  operand : (VectorScan.vec (mode.input x)).stores m v
  offsets : (VectorScan.vec x.center).stores m c
  radius : Rational.Pair m 57 r

private def reserved : Finset ℕ := paramsCells ∪ {57,58,175,176,177}
private def localCells := VectorScan.scratch \ reserved
private def touches (dst : ℕ) : Finset ℕ := localCells ∪ {dst,dst+1}

private theorem Data.transport {mode : Mode} {x : Layout w n} {A : RationalBasis n} {v c : Vec n}
    {r : ℚ} {m u : Memory} {F : Finset ℕ}
    (h : Data mode x A v c r m) (keep : SameOutside F m u)
    (params : Disjoint paramsCells F) (radius : 57 ∉ F ∧ 58 ∉ F)
    (matrix : ∀ i ∈ VectorScan.cells (mode.matrix x) (n*n), i ∉ F)
    (operand : ∀ i ∈ VectorScan.cells (mode.input x) n, i ∉ F)
    (center : ∀ i ∈ VectorScan.cells x.center n, i ∉ F) : Data mode x A v c r u :=
  ⟨h.params.keep keep params,matrix_keep matrix keep h.matrix,within operand keep h.operand,
    within center keep h.offsets,VectorScan.keep keep radius.1 radius.2 h.radius⟩

private theorem scope {dst : ℕ} (mode : Mode) :
    (prepWrites ∪ kernelWrites mode dst) ⊆ touches dst := by
  have h : Projection.storeWrites dst ⊆ touches dst := by
    intro r hr
    rcases (show r = 147 ∨ r = 148 ∨ r = dst ∨ r = dst+1 from by
      simpa [Projection.storeWrites] using hr) with rfl|rfl|rfl|rfl
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · simp [touches]
    · simp [touches]
  cases mode
  · exact Finset.union_subset (Finset.Subset.trans (by decide : prepWrites ⊆ localCells)
      Finset.subset_union_left) (Finset.union_subset
      (Finset.Subset.trans (by decide : inverseWrites ⊆ localCells) Finset.subset_union_left) h)
  · change prepWrites ∪ (_ ∪ Projection.storeWrites dst) ⊆ touches dst
    have p : prepWrites ⊆ localCells := by decide
    have b : DotProduct.writes ∪ Projection.loadWrites ∪ Normalize.writes ∪ Geometry.faceWrites ⊆ localCells := by decide
    exact Finset.union_subset (p.trans Finset.subset_union_left)
      (Finset.union_subset (b.trans Finset.subset_union_left) h)

private theorem cells_away (mode : Mode) (x : Layout w n) (i : Fin n)
    : let dst := (VectorScan.vec (mode.output x)).atIndex i.val
    (∀ j ∈ VectorScan.cells (mode.matrix x) (n*n), j ∉ touches dst) ∧
    (∀ j ∈ VectorScan.cells (mode.input x) n, j ∉ touches dst) ∧
    (∀ j ∈ VectorScan.cells x.center n, j ∉ touches dst) := by
  dsimp only
  let dst := (VectorScan.vec (mode.output x)).atIndex i.val
  have iv := i.isLt
  have := x.basisLow
  have := x.basisEnd
  have := x.centerEnd
  have := x.proposalEnd
  have := x.inverseEnd
  have := x.coeffEnd
  have gs (j : ℕ) (hj : 257 < j) (a : j ≠ dst) (b : j ≠ dst+1) : j ∉ touches dst := by
    simp [touches,localCells,VectorScan.scratch,Finset.mem_Ico,a,b,show ctl = 256 from rfl]; omega
  have ofit : dst+1 < mode.output x+2*n :=
    (Finset.mem_Ico.mp (VectorScan.pair_at (p := mode.output x) i).2).2
  have olow : mode.output x ≤ dst :=
    (Finset.mem_Ico.mp (VectorScan.pair_at (p := mode.output x) i).1).1
  cases mode <;> simp only [Mode.matrix,Mode.input,Mode.output] at * <;>
    exact ⟨fun j hj => by have h := Finset.mem_Ico.mp hj; exact gs j (by omega) (by omega) (by omega),
      fun j hj => by have h := Finset.mem_Ico.mp hj; exact gs j (by omega) (by omega) (by omega),
      fun j hj => by have h := Finset.mem_Ico.mp hj; exact gs j (by omega) (by omega) (by omega)⟩

private theorem cell {mode : Mode} {x : Layout w n} {A : RationalBasis n} {v c : Vec n} {r : ℚ}
    (i : Fin n) {m : Memory} (h : Data mode x A v c r m)
    (index : m 176 = i.val) (unit : m 177 = 1)
    {B : ℕ} (aw : ∀ i j, Rational.Width (A i j) B) (vw : ∀ j, Rational.Width (v j) B)
    (cw : ∀ j, Rational.Width (c j) B) (rw : Rational.Width r B)
    (fit : 4*(B+dotBits n B)+4 ≤ (w.env 0).width) :
    let dst := (VectorScan.vec (mode.output x)).atIndex i.val
    ∃ u k, Steps w (row mode) m u k ∧ k ≤ mode.budget n B ∧
      SameOutside (VectorScan.rowWrites dst) m u ∧ Data mode x A v c r u ∧
      u 175 = m 175 ∧ u 176 = m 176 ∧ u 177 = 1 ∧
      Rational.Pair u dst (mode.result A v c i) ∧ Rational.Width (mode.result A v c i) (mode.resultWidth n B) := by
  dsimp only
  let dst := (VectorScan.vec (mode.output x)).atIndex i.val
  obtain ⟨ml,mh,vl,vh,ol,oh⟩ := locations mode x
  obtain ⟨cl,_,_,_,dim,_,cfit⟩ := words_bounds (x := x)
  have room : ctl < w.hi := by change 256 < w.hi; omega
  have iv := i.isLt
  have src : (VectorScan.vec x.center).atIndex i.val = x.center+2*i.val := by
    simp [VectorScan.vec,DotProduct.View.atIndex,Nat.mul_comm]
  have dlo : 257 < dst := ol.trans_le (Finset.mem_Ico.mp (VectorScan.pair_at (p := mode.output x) i).1).1
  have dhi : dst+1 < w.hi := (VectorScan.fits ol oh).2.2 i
  obtain ⟨pre,pf,header,rank,off,atDst⟩ := prepare_path mode x i h.params index
  have high (p k : ℕ) (hp : 257 < p) : ∀ j ∈ VectorScan.cells p k, j ∉ prepWrites := by
    intro j hj
    have high := (Finset.mem_Ico.mp hj).1
    simp [prepWrites]; omega
  have data := h.transport pf (by decide) (by decide) (high _ _ ml) (high _ _ vl) (high _ _ cl)
  have offset : Rational.Pair (evalBlock (prepare mode) m) (x.center+2*i.val) (c i) :=
    src ▸ data.offsets i
  have one : ∃ u k, Steps w mode.kernel (evalBlock (prepare mode) m) u k ∧
      10+k ≤ mode.budget n B ∧
      SameOutside (kernelWrites mode dst) (evalBlock (prepare mode) m) u ∧
      Rational.Pair u dst (mode.result A v c i) ∧ Rational.Width (mode.result A v c i) (mode.resultWidth n B) := by
    cases mode
    · obtain ⟨u,k,run,kb,f,p,b⟩ := inverse_path _ _ _ _ (matrix_fits ml mh i)
        (VectorScan.fits vl vh) header rank (data.matrix i) data.operand (aw i) vw
        atDst dlo dhi dim (by omega)
      exact ⟨u,k,run,by simp [Mode.budget]; omega,f,p,b⟩
    · obtain ⟨u,k,run,kb,f,p,b,_,_⟩ := Projection.path _ _ _ _ (c i) r (matrix_fits ml mh i)
        (VectorScan.fits vl vh) rank header (data.matrix i) data.operand (aw i) vw off atDst
        offset data.radius (cw i) rw (by omega) (by omega) dlo dhi dim room fit
      have hb : k ≤ 132+20*n+30*dotBits n B+60*(B+dotBits n B) := kb
      exact ⟨u,k,run,by simp [Mode.budget]; omega,f,p,b⟩
  obtain ⟨u,k,run,kb,f,p,b⟩ := one
  have frame := (pf.union_trans f).mono (scope (dst := dst) mode)
  have fixed (a : ℕ) (ha : a ∈ reserved) (lo : a ≤ 257) : a ∉ touches dst := by
    simp [touches,localCells,ha,show a ≠ dst by omega,show a ≠ dst+1 by omega]
  have saved := cells_away mode x i
  have live : Disjoint paramsCells (touches dst) := Finset.disjoint_left.mpr (by
    intro j hj
    exact fixed j (Finset.mem_union_left _ hj)
      (by have h := (by decide : paramsCells ⊆ Finset.range 258) hj; exact Nat.le_of_lt_succ (Finset.mem_range.mp h)))
  have subset : touches dst ⊆ VectorScan.rowWrites dst :=
    Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left) Finset.subset_union_right
  refine ⟨u,10+k,pre.seq run,kb,frame.mono subset,
    h.transport frame live ⟨fixed 57 (by decide) (by decide),fixed 58 (by decide) (by decide)⟩
      saved.1 saved.2.1 saved.2.2,
    frame 175 (fixed 175 (by decide) (by decide)),frame 176 (fixed 176 (by decide) (by decide)),
    (frame 177 (fixed 177 (by decide) (by decide))).trans unit,p,b⟩

theorem path {mode : Mode} {x : Layout w n} {A : RationalBasis n} {v c : Vec n} {r : ℚ} {m : Memory}
    (start : Data mode x A v c r m) {B : ℕ}
    (aw : ∀ i j, Rational.Width (A i j) B) (vw : ∀ j, Rational.Width (v j) B)
    (cw : ∀ j, Rational.Width (c j) B) (rw : Rational.Width r B)
    (fit : 4*(B+dotBits n B)+4 ≤ (w.env 0).width) :
    ∃ u k, Steps w (code mode) m u k ∧ k ≤ 6+n*(mode.budget n B+5) ∧
      SameOutside (VectorScan.writes (mode.output x) n) m u ∧ Data mode x A v c r u ∧
      (VectorScan.vec (mode.output x)).stores u (mode.result A v c) ∧
      ∀ i, Rational.Width (mode.result A v c i) (mode.resultWidth n B) := by
  obtain ⟨ml,_,vl,_,ol,oh⟩ := locations mode x
  obtain ⟨cl,_,_,_,_,_,_⟩ := words_bounds (x := x)
  let I (i : ℕ) (m : Memory) := Data mode x A v c r m ∧
    ∀ j : Fin n, j.val < i → Rational.Width (mode.result A v c j) (mode.resultWidth n B)
  have stable {p k : ℕ} (lo : 257 < p) : ∀ i ∈ VectorScan.cells p k, i ∉ ({175,176,177,ctl} : Finset ℕ) := by
    intro i hi
    have hs := (Finset.mem_Ico.mp hi).1
    simp [show ctl = 256 from rfl]; omega
  obtain ⟨u,k,run,kb,frame,hm,out⟩ := VectorScan.path (v := mode.result A v c) I
    ⟨start,by intro j hj; omega⟩ start.params.dim ol oh
    (fun _ _ _ h f => ⟨h.1.transport f (by decide) (by decide) (stable ml) (stable vl) (stable cl),h.2⟩)
    (by
      intro i m h idx one
      obtain ⟨u,k,run,kb,f,p,l,j,o,word,wide⟩ := cell i h.1 idx one aw vw cw rw fit
      refine ⟨u,k,run,kb,f,⟨p,?_⟩,l,j,o,word⟩
      intro j le
      by_cases hd : j.val = i.val
      · rw [Fin.ext hd]; exact wide
      · exact h.2 j (by omega))
  exact ⟨u,k,run,kb,frame,hm.1,out,fun i => hm.2 i i.isLt⟩

end LinftySVP.Layered.Main.Impl.Leaf.Rows
