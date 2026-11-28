import LinftySVP.Layered.Impl.Leaf.Rows
import LinftySVP.Layered.Impl.Leaf.Cube

/-! On a successful rank draw, compute the actual proposed point and set the
retention branch exactly when it lies in the half-open cube. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.ProposalGeometry

open Algorithm Structured Model Kit ReduceBasis GeometryLayout
open private Cube.writes_bank from LinftySVP.Layered.Impl.Leaf.Cube

def check : Ops := [.const 190 0,.add 150 27 190,.add 151 180 190]
def checkWrites : Finset ℕ := {150,151,190}
def code : Text := .seq Displacement.code (.seq (Rows.code .inverse)
  (.seq (Rows.code .forward) (.seq (block check) Cube.code)))

structure Budget {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) (w : Window) where
  digitBits : ℕ
  inverseBits : ℕ
  forwardBits : ℕ
  positive : 0 < digitBits
  digits : Displacement.WordBudget d c rank digitBits
  displacement : 6*digitBits+3 ≤ inverseBits
  floor : Rows.dotBits n inverseBits ≤ forwardBits
  inverse : ∀ i j, Rational.Width (rationalInverse d.gamma.basis i j) inverseBits
  basis : ∀ i j, Rational.Width (d.gamma.basis i j) forwardBits
  offsets : ∀ i, Rational.Width (c i) (min inverseBits forwardBits)
  radius : Rational.Width (Leaf.radius d) (min inverseBits forwardBits)
  inverseFit : 4*(inverseBits+Rows.dotBits n inverseBits)+4 ≤ (w.env 0).width
  forwardFit : 4*(forwardBits+Rows.dotBits n forwardBits)+4 ≤ (w.env 0).width

def cost (n B I F : ℕ) :=
  Displacement.cost n B + (6+n*(Rows.Mode.inverse.budget n I+5)) +
    (6+n*(Rows.Mode.forward.budget n F+5)) + 9+24*n

def writes {w n} (x : Layout w n) :=
  (VectorScan.writes x.proposal n ∪ VectorScan.writes x.coeff n) ∪ (checkWrites ∪ Cube.writes)

private theorem widen {x : ℚ} {B K : ℕ} (width : Rational.Width x B) (h : B ≤ K) :
    Rational.Width x K := ⟨width.num.trans h,width.den.trans h⟩

private theorem check_path {w n} {x : Layout w n} {m : Memory} (params : Params x m) :
    let u := evalBlock check m
    Steps w (block check) m u 3 ∧ SameOutside checkWrites m u ∧ u 150 = n ∧ u 151 = x.proposal := by
  obtain ⟨_,low,_,_,nf,high,_⟩ := words_bounds (x := x)
  have room : 256 < w.hi := by omega
  have nw : addressBits n ≤ (w.env 0).width := address_word nf
  have pw : addressBits x.proposal ≤ (w.env 0).width := address_word (by omega)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w check m := by
    simp [check,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,params.dim,params.proposal,nw,pw,zero] <;> omega
  have owned : writesIn checkWrites check m := by
    simp [check,checkWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ safe,evalBlock_frame owned,by
    simp [check,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,params.dim,params.proposal]⟩

private theorem untouched {n : ℕ} {base len other : ℕ}
    (mainLow : 257 < base)
    (sep : base+2*len ≤ other ∨ other+2*n ≤ base) :
    ∀ i ∈ VectorScan.cells base len, i ∉ VectorScan.writes other n := by
  intro i hi
  have h := Finset.mem_Ico.mp hi
  simp [VectorScan.writes,VectorScan.scratch,VectorScan.cells,Finset.mem_Ico,show ctl = 256 from rfl]
  omega

private theorem coeff_eq {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) :
    Rows.Mode.inverse.result (rationalInverse d.gamma.basis) (Displacement.value d c rank) c =
      Projection.coefficients d c rank := rfl

private theorem point_eq {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) :
    Rows.Mode.forward.result d.gamma.basis (Projection.coefficients d c rank) c = Leaf.point d c rank := by
  funext i
  exact Projection.point_row d c rank i

theorem path {w : Window} {n : ℕ} {x : Layout w n} {m : Memory}
    {d : GridData n} {c : Vec n} {rank : ℕ}
    (params : Params x m) (values : Displacement.Values d m) (rd : m 45 = rank)
    (offsets : (VectorScan.vec x.center).stores m c)
    (basis : ∀ i : Fin n, (matrixRow x.basis i).stores m (d.gamma.basis i))
    (inverse : ∀ i : Fin n, (matrixRow x.inverse i).stores m (rationalInverse d.gamma.basis i))
    (b : Budget d c rank w) :
    ∃ u k, Steps w code m u k ∧ k ≤ cost n b.digitBits b.inverseBits b.forwardBits ∧
      SameOutside (writes x) m u ∧
      Copy.Stored u x.proposal (wordsV (Leaf.point d c rank)) ∧
      (u 3 = 1 ↔ Leaf.point d c rank ∈ cube (Leaf.radius d)) ∧ (u 3 = 0 ∨ u 3 = 1) ∧
      (∀ i, Rational.Width (Leaf.point d c rank i) (Rows.projectedBits n b.forwardBits)) ∧ Params x u := by
  let I := rationalInverse d.gamma.basis
  let A := d.gamma.basis
  let C := Displacement.value d c rank
  let K := Projection.coefficients d c rank
  let R := Leaf.radius d
  obtain ⟨cl,pl,il,kl,_,ph,ch⟩ := words_bounds (x := x)
  have cSep := x.centerEnd
  have pSep := x.proposalEnd
  have bSep := x.basisEnd
  have iSep := x.inverseEnd
  have kTop := x.coeffEnd
  have digitFit : 6*b.digitBits+3 ≤ (w.env 0).width :=
    b.displacement.trans (by have := b.inverseFit; omega)
  obtain ⟨v,i,shift,sh,vf,ctx,vv,V,wd⟩ :=
    Displacement.path params values rd offsets b.digits b.positive digitFit
  have init : Rows.Data .inverse x I C c R v :=
    ⟨ctx,matrix_keep (untouched il (Or.inr pSep)) vf inverse,V,
      within (untouched cl (Or.inl cSep)) vf offsets,vv.radius⟩
  obtain ⟨y,j,coef,jb,yf,out,raw,kw⟩ := Rows.path init b.inverse
    (fun i => widen (wd i) b.displacement) (fun i => widen (b.offsets i) (min_le_left ..))
    (widen b.radius (min_le_left ..)) b.inverseFit
  rw [coeff_eq d c rank] at raw kw
  have disjoint : ∀ r ∈ VectorScan.cells x.basis (n*n),
      r ∉ VectorScan.writes x.proposal n ∪ VectorScan.writes x.coeff n := by
    intro r hr
    exact fun hm => (Finset.mem_union.mp hm).elim
      (untouched x.basisLow (Or.inl (by omega)) _ hr)
      (untouched x.basisLow (Or.inl (by omega)) _ hr)
  have next : Rows.Data .forward x A K c R y :=
    ⟨out.params,matrix_keep disjoint (vf.union_trans yf) basis,raw,out.offsets,out.radius⟩
  obtain ⟨s,k,project,kb,sf,last,stored,vw⟩ := Rows.path next b.basis
    (fun i => widen (kw i) b.floor) (fun i => widen (b.offsets i) (min_le_right ..))
    (widen b.radius (min_le_right ..)) b.forwardFit
  rw [point_eq d c rank] at stored vw
  obtain ⟨prep,pf,count,ptr⟩ := check_path last.params
  have stable (r : ℕ) (high : 257 < r) : r ∉ checkWrites := by simp [checkWrites]; omega
  have here := within (p := x.proposal) (fun r hr => stable r (pl.trans_le (Finset.mem_Ico.mp hr).1)) pf stored
  have r' := VectorScan.keep pf (by decide) (by decide) last.radius
  have wd' : Rational.Width R (Rows.projectedBits n b.forwardBits) :=
    widen b.radius (by unfold Rows.projectedBits; have := min_le_right b.inverseBits b.forwardBits; omega)
  have fit : 2*Rows.projectedBits n b.forwardBits+2 ≤ (w.env 0).width := by
    unfold Rows.projectedBits; have := b.forwardFit; omega
  obtain ⟨u,l,screen,lb,uf,inside,flag⟩ := Cube.path (Leaf.point d c rank) R count ptr r'
    (fun i => by simpa [VectorScan.vec,DotProduct.View.atIndex,Nat.mul_comm] using here i) vw wd' pl ph fit
  have kept : (VectorScan.vec x.proposal).stores u (Leaf.point d c rank) := by
    refine within ?_ uf here
    intro r hr conflict
    have below := Cube.writes_bank conflict
    have above := (Finset.mem_Ico.mp hr).1
    omega
  have a : VectorScan.writes x.proposal n ⊆ writes x :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have b' : VectorScan.writes x.coeff n ⊆ writes x :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have lastFrame := (pf.union_trans uf).mono (show checkWrites ∪ Cube.writes ⊆ writes x from Finset.subset_union_right)
  refine ⟨u,i+(j+(k+(3+l))),shift.seq (coef.seq (project.seq (prep.seq screen))),?_,
    ((((vf.mono a).trans (yf.mono b')).trans (sf.mono a)).trans lastFrame),
    VectorScan.words_of_stores kept,inside,flag,vw,
    (last.params.keep pf (by decide)).keep uf (by decide)⟩
  unfold cost
  omega

end LinftySVP.Layered.Main.Impl.Leaf.ProposalGeometry
