import LinftySVP.Layered.Impl.Leaf.GeometryLayout
import LinftySVP.Layered.Impl.Leaf.Proposal

/-! Expand the sampled rank in little-endian order and subtract the original
offset, storing each exact rational displacement in the proposal buffer. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Displacement

open Algorithm Structured Model Kit ReduceBasis GeometryLayout
open private loadOps load_path storeOps store_path from LinftySVP.Layered.Impl.Leaf.Projection
open private raw_eq from LinftySVP.Layered.Impl.Leaf.Proposal

set_option maxRecDepth 8192

def value {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) : Vec n := offset d rank-c

def addressOps : Ops := [.mul 186 176 178,.add 145 184 186,.add 146 180 186]
def row : Text := .seq (block addressOps) (.seq Proposal.code (.seq (block loadOps)
  (.seq (Rational.code .sub) (block storeOps))))
def code : Text := VectorScan.code row
def rowCost (B : ℕ) := 119+30*(3*B+1)+60*(3*B+1)
def cost (n B : ℕ) := 6+n*(rowCost B+5)

abbrev addressWrites : Finset ℕ := {145,146,186}
abbrev rationalWrites : Finset ℕ := addressWrites ∪ Proposal.writes ∪ Projection.loadWrites ∪ Normalize.writes

structure Values {n : ℕ} (d : GridData n) (m : Memory) : Prop where
  radix : m 46 = (2*halfSide d).toNat
  half : m 47 = halfSide d
  delta : Rational.Pair m 48 d.delta
  radius : Rational.Pair m 57 (Leaf.radius d)

def valueRegs : Finset ℕ := {46,47,48,49,57,58}

theorem Values.keep {n : ℕ} {d : GridData n} {m u : Memory} {F : Finset ℕ}
    (h : Values d m) (keep : SameOutside F m u) (apart : Disjoint valueRegs F) : Values d u := by
  have stable (i : ℕ) (hi : i ∈ valueRegs) := keep i (fun ho => Finset.disjoint_left.mp apart hi ho)
  exact ⟨(stable 46 (by decide)).trans h.radix,(stable 47 (by decide)).trans h.half,
    ⟨(stable 48 (by decide)).trans h.delta.num,(stable 49 (by decide)).trans h.delta.den⟩,
    ⟨(stable 57 (by decide)).trans h.radius.num,(stable 58 (by decide)).trans h.radius.den⟩⟩

structure WordBudget {n : ℕ} (d : GridData n) (c : Vec n) (rank B : ℕ) : Prop where
  rank : bits (rank : ℤ) ≤ B
  radix : bits ((2*halfSide d).toNat : ℤ) ≤ B
  half : bits (halfSide d) ≤ B
  delta : Rational.Width d.delta B
  offset : ∀ i, Rational.Width (c i) B

private theorem coord_width (δ : ℚ) (b : ℤ) (radix k B : ℕ)
    (kw : bits (k:ℤ) ≤ B) (bw : bits b ≤ B) (dw : Rational.Width δ B) :
    Rational.Width (Proposal.coord δ b radix k) (3*B+1) := by
  have diff := Random.bits_sub_le _ _ ((cast_bits_le (Nat.mod_le k radix)).trans kw) bw
  have mul := Random.bits_mul_le δ.num ((k%radix : ℕ)-b)
  have den : 0 < (δ.den : ℤ) := by exact_mod_cast δ.den_pos
  have result := Implementation.FractionNormalize.canonical_width _ _ den (3*B+1)
    (mul.trans (show bits δ.num + bits ((k%radix : ℕ)-b) ≤ 3*B+1 by have := dw.num; omega))
    (dw.den.trans (by omega))
  rw [raw_eq] at result
  exact ⟨result.1,result.2⟩

private theorem widen {x : ℚ} {B K : ℕ} (v : Rational.Width x B) (h : B ≤ K) :
    Rational.Width x K := ⟨v.num.trans h,v.den.trans h⟩

private theorem addresses {w : Window} {n : ℕ} {x : Layout w n} {m : Memory}
    (params : Params x m) (i : Fin n) (index : m 176 = i.val) :
    let u := evalBlock addressOps m
    Steps w (block addressOps) m u 3 ∧ SameOutside addressWrites m u ∧
      u 145 = (x.center+2*i.val : ℕ) ∧ u 146 = (x.proposal+2*i.val : ℕ) := by
  obtain ⟨lo,lp,_,_,dim,bp,bc⟩ := words_bounds (x := x)
  have iv := i.isLt
  let tr : List Merge.Words.Instruction :=
    [.mul 186 176 178 i.val 2,
     .add 145 184 186 x.center (i.val*2),.add 146 180 186 x.proposal (i.val*2)]
  have eq : tr.map Merge.Words.Instruction.op = addressOps := rfl
  have valid : Merge.Words.valid w addressWrites tr m := by
    simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
      Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,index,
      params.two,params.center,params.proposal] <;> omega
  obtain ⟨safe,fr,rep⟩ := Merge.Words.trace (by (change 256 < w.hi; omega)) valid
  rw [eq] at safe fr rep
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [rep]
  simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply,Nat.mul_comm]

private structure Cursor {w : Window} {n : ℕ} (x : Layout w n) (d : GridData n)
    (c : Vec n) (rank i : ℕ) (m : Memory) : Prop where
  params : Params x m
  values : Values d m
  quot : m 45 = (rank / ((2*halfSide d).toNat)^i : ℕ)
  center : (VectorScan.vec x.center).stores m c

private theorem keeps_cursor {w : Window} {n : ℕ} {x : Layout w n} {d : GridData n}
    {c : Vec n} {rank i : ℕ} {m u : Memory} {F : Finset ℕ}
    (h : Cursor x d c rank i m) (f : SameOutside F m u)
    (p : Disjoint paramsCells F) (v : Disjoint valueRegs F)
    (q : 45 ∉ F) (s : ∀ r ∈ VectorScan.cells x.center n, r ∉ F) :
    Cursor x d c rank i u :=
  ⟨h.params.keep f p,h.values.keep f v,(f _ q).trans h.quot,within s f h.center⟩

private def envelope (B : ℕ) := 3*B+1

private theorem cell {w : Window} {n : ℕ} {x : Layout w n} {d : GridData n} {c : Vec n}
    {rank B : ℕ} (words : WordBudget d c rank B) (pos : 0 < B)
    (fit : 6*B+3 ≤ (w.env 0).width) (i : Fin n) (m : Memory)
    (h : Cursor x d c rank i.val m) (index : m 176 = i.val) (unit : m 177 = 1) :
    let dst := (VectorScan.vec x.proposal).atIndex i.val
    ∃ u k, Steps w row m u k ∧ k ≤ rowCost B ∧ SameOutside (VectorScan.rowWrites dst) m u ∧
      Cursor x d c rank (i.val+1) u ∧ u 175 = m 175 ∧ u 176 = m 176 ∧ u 177 = 1 ∧
      Rational.Pair u dst (value d c rank i) ∧ Rational.Width (value d c rank i) (6*B+3) := by
  dsimp only
  let src := x.center+2*i.val
  let dst := (VectorScan.vec x.proposal).atIndex i.val
  let z := rank / ((2*halfSide d).toNat)^i.val
  let q := Proposal.coord d.delta (halfSide d) (2*halfSide d).toNat z
  obtain ⟨cl,pl,_,_,_,pfit,cfit⟩ := words_bounds (x := x)
  have room : ctl < w.hi := by change 256 < w.hi; omega
  have iv := i.isLt
  have sl : 257 < src := by dsimp [src]; omega
  have sf : src+1 < w.hi := by dsimp [src]; omega
  have dl : 257 < dst := by dsimp [dst,VectorScan.vec,DotProduct.View.atIndex]; omega
  have df : dst+1 < w.hi := (VectorScan.fits pl pfit).2.2 i
  have keep (F : Finset ℕ) (bank : F ⊆ VectorScan.scratch) :
      ∀ j ∈ VectorScan.cells x.center n, j ∉ F := by
    intro j hj contra
    have lo := (Finset.mem_Ico.mp hj).1
    have lt := VectorScan.scratch_bank (bank contra)
    omega
  have zw : bits (z : ℤ) ≤ B := (cast_bits_le (Nat.div_le_self ..)).trans words.rank
  obtain ⟨head,hf,off,dest⟩ := addresses h.params i index
  let v := evalBlock addressOps m
  have va := h.values.keep hf (by decide)
  have args : Proposal.DigitInput v d.delta (halfSide d) (2*halfSide d).toNat z :=
    ⟨(hf 45 (by decide)).trans h.quot,va.radix,va.half,va.delta.num,va.delta.den⟩
  obtain ⟨s,dk,did,db,sf',num,den,next⟩ := Proposal.digit_run args
    ⟨zw,words.radix,words.half,words.delta.num,words.delta.den⟩ room pos (by omega)
  have saved : Rational.Pair s src (c i) := by
    have data := h.center i
    have loc : (VectorScan.vec x.center).atIndex i.val = src := by
      simp [VectorScan.vec,DotProduct.View.atIndex,src,Nat.mul_comm]
    rw [loc] at data
    refine VectorScan.keep (hf.union_trans sf') ?_ ?_ data
    · have hi := Finset.mem_Ico.mp (loc ▸ (VectorScan.pair_at (p := x.center) i).1)
      exact keep _ (by decide) src (Finset.mem_Ico.mpr hi)
    · exact keep _ (by decide) (src+1) (by
        simp [VectorScan.cells,Finset.mem_Ico,src]; omega)
  have cw := coord_width d.delta (halfSide d) (2*halfSide d).toNat z B zw words.half words.delta
  obtain ⟨load,lf,pair⟩ := load_path ((sf' 145 (by decide)).trans off) saved
    (words.offset i) sl sf (by omega)
  have input : Rational.Pair (evalBlock loadOps s) 10 q :=
    VectorScan.keep lf (by decide) (by decide) ⟨num,den⟩
  obtain ⟨t,r,sub,rb,rf,pt,pw⟩ := Rational.run .sub q (c i) (envelope B) input pair
    cw (widen (words.offset i) (by unfold envelope; omega)) room (by unfold envelope; omega)
  have core := ((hf.union_trans sf').union_trans lf).union_trans rf
  have dstEq : (x.proposal+2*i.val) = dst := by
    simp [dst,VectorScan.vec,DotProduct.View.atIndex,Nat.mul_comm]
  have pointer : t 146 = dst :=
    (rf 146 (by decide)).trans ((lf 146 (by decide)).trans ((sf' 146 (by decide)).trans (dest.trans (congrArg Nat.cast dstEq))))
  obtain ⟨write,wf,out⟩ := store_path pointer pt pw dl df (by unfold envelope at *; omega)
  have changes := core.union_trans wf
  have bank (r : ℕ) (hr : r ∉ rationalWrites) (lo : r ≤ 257) (sp : r ≠ 147 ∧ r ≠ 148) :
      evalBlock storeOps t r = m r := by
    exact (wf r (by simp [Projection.storeWrites,sp.1,sp.2]; omega)).trans (core r hr)
  have scope : rationalWrites ∪ Projection.storeWrites dst ⊆ VectorScan.rowWrites dst := by
    have s : rationalWrites ⊆ VectorScan.scratch := by decide
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_left _ (s h)
    · simp only [Projection.storeWrites,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [VectorScan.rowWrites,VectorScan.scratch,Finset.mem_Ico,show ctl = 256 from rfl]
  have hq : q = offset d rank i := Proposal.digit_matches d rank i
  have out' : Rational.Pair (evalBlock storeOps t) dst (value d c rank i) := by
    simpa [Rational.Kind.value,value,hq] using out
  have param (r : ℕ) (hr : r ∈ paramsCells) : evalBlock storeOps t r = m r := by
    have data : r ≤ 257 ∧ r ∉ rationalWrites ∧ r ≠ 147 ∧ r ≠ 148 := by
      simp [paramsCells,Finset.mem_Icc] at hr
      rcases hr with rfl|hr
      · decide
      · have : r ∈ Finset.Icc 178 184 := Finset.mem_Icc.mpr hr
        exact (by decide : ∀ r ∈ Finset.Icc 178 184,
          r ≤ 257 ∧ r ∉ rationalWrites ∧ r ≠ 147 ∧ r ≠ 148) r this
    exact bank r data.2.1 data.1 data.2.2
  have fixed (r : ℕ) (hr : r ∈ valueRegs) : evalBlock storeOps t r = m r := by
    have data : r ≤ 257 ∧ r ∉ rationalWrites ∧ r ≠ 147 ∧ r ≠ 148 :=
      (by decide : ∀ r ∈ valueRegs, r ≤ 257 ∧ r ∉ rationalWrites ∧ r ≠ 147 ∧ r ≠ 148) r hr
    exact bank r data.2.1 data.1 data.2.2
  refine ⟨_,3+(dk+(4+(r+4))),head.seq (did.seq (load.seq (sub.seq write))),?_,changes.mono scope,
    ⟨⟨(param 27 (by decide)).trans h.params.dim,(param 178 (by decide)).trans h.params.two,
      (param 179 (by decide)).trans h.params.stride,(param 180 (by decide)).trans h.params.proposal,
      (param 181 (by decide)).trans h.params.coeff,(param 182 (by decide)).trans h.params.inverse,
      (param 183 (by decide)).trans h.params.basis,(param 184 (by decide)).trans h.params.center⟩,
      ⟨(fixed 46 (by decide)).trans h.values.radix,(fixed 47 (by decide)).trans h.values.half,
       ⟨(fixed 48 (by decide)).trans h.values.delta.num,(fixed 49 (by decide)).trans h.values.delta.den⟩,
       ⟨(fixed 57 (by decide)).trans h.values.radius.num,(fixed 58 (by decide)).trans h.values.radius.den⟩⟩,
      ?_,?_⟩,
    bank 175 (by decide) (by decide) (by decide),bank 176 (by decide) (by decide) (by decide),
    (bank 177 (by decide) (by decide) (by decide)).trans unit,out',?_⟩
  · unfold rowCost envelope at *
    omega
  · have stay : 45 ∉ Projection.storeWrites dst := by simp [Projection.storeWrites]; omega
    rw [wf 45 stay,rf 45 (by decide),lf 45 (by decide),next]
    congr 1
    simp [z,Nat.div_div_eq_div_mul,pow_succ]
  · refine within (F := VectorScan.rowWrites dst) ?_ (changes.mono scope) h.center
    intro j hj
    have sep := x.centerEnd
    have range := Finset.mem_Ico.mp hj
    have lb : x.proposal ≤ dst := by dsimp [dst,VectorScan.vec,DotProduct.View.atIndex]; omega
    simp [VectorScan.rowWrites,VectorScan.scratch,Finset.mem_Ico,show ctl = 256 from rfl]
    omega
  · rw [show 6*B+3 = 2*envelope B+1 by unfold envelope; omega]
    simpa [Rational.Kind.value,value,hq] using pw

theorem path {w : Window} {n : ℕ} {x : Layout w n} {d : GridData n} {c : Vec n}
    {rank B : ℕ} {m : Memory}
    (params : Params x m) (values : Values d m) (r : m 45 = rank)
    (center : (VectorScan.vec x.center).stores m c) (words : WordBudget d c rank B)
    (pos : 0 < B) (fit : 6*B+3 ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ cost n B ∧ SameOutside (VectorScan.writes x.proposal n) m u ∧
      Params x u ∧ Values d u ∧ (VectorScan.vec x.proposal).stores u (value d c rank) ∧
      ∀ i, Rational.Width (value d c rank i) (6*B+3) := by
  obtain ⟨cl,pl,_,_,_,pfit,_⟩ := words_bounds (x := x)
  let I (i : ℕ) (v : Memory) := Cursor x d c rank i v ∧
    ∀ j : Fin n, j.val < i → Rational.Width (value d c rank j) (6*B+3)
  have start : I 0 m := ⟨⟨params,values,by simpa using r,center⟩,by intro i h; omega⟩
  have transfer (i : ℕ) (m u : Memory) (h : I i m) (f : SameOutside {175,176,177,ctl} m u) :
      I i u := ⟨keeps_cursor h.1 f (by decide) (by decide) (by decide) (by
        intro j hj; have lo := (Finset.mem_Ico.mp hj).1
        simp [show ctl = 256 from rfl]; omega), h.2⟩
  obtain ⟨u,k,p,kb,frame,out,stored⟩ := VectorScan.path (v := value d c rank) I start
    params.dim pl pfit transfer (by
      intro i m hm index one
      obtain ⟨u,k,run,kb,stay,next,ct,atI,one',pair,width⟩ := cell words pos fit i m hm.1 index one
      refine ⟨u,k,run,kb,stay,⟨next,?_⟩,ct,atI,one',pair⟩
      intro j hj
      by_cases h : j.val = i.val
      · rw [Fin.ext h]; exact width
      · exact hm.2 j (by omega))
  exact ⟨u,k,p,kb,frame,out.1.params,out.1.values,stored,fun i => out.2 i i.isLt⟩

end LinftySVP.Layered.Main.Impl.Leaf.Displacement
