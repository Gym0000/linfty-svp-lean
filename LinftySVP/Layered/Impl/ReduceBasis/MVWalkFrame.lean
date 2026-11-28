import LinftySVP.Layered.Impl.ReduceBasis.MVFaceBorrow
import LinftySVP.Layered.Impl.ReduceBasis.MVResidual
import LinftySVP.Layered.Impl.ReduceBasis.MVArrayViews
import LinftySVP.Layered.Impl.ReduceBasis.MVSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

structure Arrangement {m d} (B : Mat m d) (V : List (Coeff d)) (p pitch tp vp zp xp : ℕ) : Prop where
  above : 257<zp
  basis : ∀ i : Fin m, ∀ j : Fin d, p+i.val*pitch+2*j.val+1<zp
  point : tp+2*m≤zp
  facets : vp+V.length*d≤zp
  residual : zp+d≤xp

def iterationRegs : Finset ℕ := locals 152 ∪ {153,154,165,177,216,217}
def iterationWrites (m d zp xp : ℕ) := iterationRegs ∪ (words zp d ∪ words xp (2*m))

/-- The original target and facet inputs are below the live coefficient
buffer. The residual and current vector occupy nonoverlapping slices. -/
structure Frame {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (a : Memory) : Prop where
  layout : Arrangement B V p s tp vp zp xp
  matrix : BasisAt B p s a
  point : PointAt a tp t
  vecs : ∀ i : Fin V.length, CoeffAt a (vp+i.val*d) V[i]
  aboveV : 257<vp
  homeT : a originalT.val=(tp : ℤ)
  homeWidth : a savedWidth.val=(pwidth t : ℤ)
  facetPtr : a facets.val=(vp : ℤ)
  listLen : a count.val=(V.length : ℤ)
  currentPtr : a current.val=(zp : ℤ)
  outPtr : a residual.val=(xp : ℤ)
  widthB : a wb.val=(width B : ℤ)
  scaleVal : a scale.val=(n : ℤ)
  literals : Literals a

/-- The matrix, target and facet vectors all lie below the working buffers. -/
theorem Arrangement.keepData {m d B V p s tp vp zp xp} {a b : Memory} {t : Point m}
    (lay : @Arrangement m d B V p s tp vp zp xp) (matrix : BasisAt B p s a) (point : PointAt a tp t)
    (vecs : ∀ i : Fin V.length, CoeffAt a (vp+i.val*d) V[i])
    (reg : ∀ i∈({160,161,162,164} : Finset ℕ), b i=a i)
    (mem : ∀ i : ℕ, 257 < i → i < zp → b i=a i) :
    BasisAt B p s b ∧ PointAt b tp t ∧ ∀ i : Fin V.length, CoeffAt b (vp+i.val*d) V[i] := by
  have pair {i : ℕ} {q : ℚ} (lo : 257 < i) (hi : i+1 < zp) (v : Rational.Pair a i q) : Rational.Pair b i q :=
    ⟨(mem _ lo (by omega)).trans v.num,(mem _ (by omega) hi).trans v.den⟩
  have high := matrix.above
  refine ⟨⟨(reg _ (by decide)).trans matrix.height,(reg _ (by decide)).trans matrix.columns,
    (reg _ (by decide)).trans matrix.first,(reg _ (by decide)).trans matrix.pitch,high,
    fun i j => pair (by omega) (lay.basis i j) (matrix.cell i j)⟩,?_,?_⟩
  · rcases point with null|⟨hp,val⟩
    · exact Or.inl null
    · exact Or.inr ⟨hp,fun i => pair (by omega) (by have := lay.point; have := i.isLt; omega) (val i)⟩
  · intro i; rcases vecs i with null|⟨hp,val⟩
    · exact Or.inl null
    · have span := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at span
      exact Or.inr ⟨hp,fun j => (mem _ (by omega) (by have := j.isLt; have := lay.facets; omega)).trans (val j)⟩

theorem Arrangement.keepInput {m d B t V p s tp vp zp xp a b R H} (lay : @Arrangement m d B V p s tp vp zp xp)
    (h : Face.Input B t V p s tp vp a) (fr : SameOutside (R∪H) a b) (bank : R⊆Face.bankArea)
    (ports : ∀ i ∈ (priceReads ∪ ({166,167} : Finset ℕ)), i ∉ R) (above : ∀ i ∈ H, zp ≤ i) : Face.Input B t V p s tp vp b := by
  have high := lay.above
  have reg (i : ℕ) (hit : i∈priceReads ∪ ({166,167} : Finset ℕ)) := fr i (Finset.notMem_union.mpr ⟨ports _ hit,fun j => by
    have := (show priceReads ∪ ({166,167} : Finset ℕ) ⊆ Finset.Ico 0 256 by decide) hit
    have := above _ j; simp only [Finset.mem_Ico] at *; omega⟩)
  obtain ⟨matrix,point,vecs⟩ := lay.keepData h.matrix h.point h.vecs
    (fun _ hi => reg _ ((by decide : ({160,161,162,164} : Finset ℕ)⊆priceReads ∪ {166,167}) hi)) (fun i lo hi =>
      fr i (Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp (bank x)).2; omega,
        fun x => by have := above _ x; omega⟩))
  exact ⟨matrix,point,(reg _ (by decide)).trans h.pointPtr,(reg _ (by decide)).trans h.listPtr,
    (reg _ (by decide)).trans h.listLen,h.above,vecs,(reg _ (by decide)).trans h.basisWidth,
    (reg _ (by decide)).trans h.pointWidth,(reg _ (by decide)).trans h.literals.1,
    (reg _ (by decide)).trans h.literals.2.1,(reg _ (by decide)).trans h.literals.2.2⟩

theorem Frame.keep {m d B t V p s tp vp zp xp n a b} (h : @Frame m d B t V p s tp vp zp xp n a)
    (f : SameOutside (iterationWrites m d zp xp) a b) : Frame B t V p s tp vp zp xp n b := by
  have hi := h.layout.above
  have dis := h.layout.residual
  have bank : iterationRegs⊆Face.bankArea := by decide
  have data (i : ℕ) (lo : 257 < i) (cap : i<zp) := f i (by
    have nr : i∉iterationRegs := fun x => by have := bank x; simp [Face.bankArea] at this; omega
    simp [iterationWrites,words,nr]; omega)
  have rg (i : R) (free : i.val∉iterationRegs) := f i.val (by
    have := i.isLt; simp [iterationWrites,words,free]; omega)
  obtain ⟨matrix,point,vecs⟩ := h.layout.keepData h.matrix h.point h.vecs (fun i hit =>
    f i (by have := (show ({160,161,162,164} : Finset ℕ) ⊆ Finset.Ico 160 165 by decide) hit
            have free := (show ∀ j∈({160,161,162,164} : Finset ℕ),j∉iterationRegs by decide) i hit
            simp [iterationWrites,words,free]; simp at this; omega)) data
  exact ⟨h.layout,matrix,point,vecs,h.aboveV,
    (rg _ (by decide)).trans h.homeT,(rg _ (by decide)).trans h.homeWidth,(rg _ (by decide)).trans h.facetPtr,
    (rg _ (by decide)).trans h.listLen,(rg _ (by decide)).trans h.currentPtr,(rg _ (by decide)).trans h.outPtr,
    (rg _ (by decide)).trans h.widthB,(rg _ (by decide)).trans h.scaleVal,(rg 44 (by decide)).trans h.literals.1,
    (rg 45 (by decide)).trans h.literals.2.1,(rg 46 (by decide)).trans h.literals.2.2⟩

def beforeFace : List Text := [residualTo residual originalT current,op (mov target residual),pointWidth target wt]
def residualWrites (m xp : ℕ) := (residualRegs ∪ {153,165}) ∪ words xp (2*m)
theorem prepare_face {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (vec : CoeffAt a zp z) :
    let x := t+position B z
    ∃ c, Physical (seqs beforeFace) a c ∧ SameOutside (residualWrites m xp) a c ∧
      Face.Input B x V p s xp vp c ∧ CoeffAt c zp z := by
  intro x
  have hi := h.layout.above
  have dis := h.layout.residual
  have mat : MetricInput B t z originalT current p s tp zp a :=
    ⟨h.matrix,h.point,vec,h.homeT,h.currentPtr,h.literals⟩
  have bounds : Below B p s tp zp xp :=
    ⟨by omega,fun i j => lt_of_lt_of_le (h.layout.basis i j) (by omega),by have := h.layout.point; omega,dis⟩
  obtain ⟨b,compute,ab,out⟩ := residual_path mat residual h.outPtr (by decide) (by decide) (by decide) bounds
  have narrow {R : Finset ℕ} (hr : R⊆iterationRegs) : R ∪ words xp (2*m) ⊆ iterationWrites m d zp xp :=
    Finset.union_subset_union hr Finset.subset_union_right
  have hb := h.keep (ab.mono (narrow (by decide)))
  let op' := mov target residual
  let c := (op'.lower bank 0).eval b false
  obtain ⟨move, bc⟩ := Physical.atomFrame op' b 165
  have hc := hb.keep (bc.mono ((show ({165} : Finset ℕ)⊆iterationRegs by decide).trans Finset.subset_union_left))
  have ptr : c target.val=(xp : ℤ) := by
    have yp : b 170=(xp : ℤ) := hb.outPtr
    simp [c,op',mov,target,residual,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,yp,hb.literals.1]
  have xc := out.keep (by decide : 256≤257) (bc.mono (by decide))
  obtain ⟨e,measure,ce,width⟩ := pointWidth_path x target wt xp c (by decide) (by decide) (by decide)
    (by decide) hc.literals hc.matrix.height ptr xc
  have he := hc.keep (ce.mono ((show insert wt.val (locals 67)⊆iterationRegs by decide).trans Finset.subset_union_left))
  have ae : SameOutside (residualWrites m xp) a e := ((ab.mono (Finset.union_subset_union (by decide : residualRegs⊆residualRegs ∪ {153,165}) (by rfl))).trans
    (bc.mono ((show ({165} : Finset ℕ)⊆residualRegs ∪ {153,165} by decide).trans Finset.subset_union_left))).trans
    (ce.mono ((show insert wt.val (locals 67)⊆residualRegs ∪ {153,165} by decide).trans Finset.subset_union_left))
  have hx := xc.keep (by decide : 256≤257) (ce.mono (by decide))
  refine ⟨e,compute.seq (move.seq (measure.seq (Physical.skip _))),ae,⟨he.matrix,hx,(ce _ (by decide)).trans ptr,
    he.facetPtr,he.listLen,he.aboveV,he.vecs,he.widthB,width,he.literals⟩,?_⟩
  rcases vec with v|⟨ph,old⟩
  · exact Or.inl v
  · refine Or.inr ⟨ph,fun i => (ae _ ?_).trans (old i)⟩
    have nr : zp+i.val∉residualRegs ∪ {153,165} := by
      have := i.isLt; simp [residualRegs,locals,show ctl=256 from rfl]; omega
    apply Finset.notMem_union.mpr; refine ⟨nr,?_⟩; simp [words]; have := i.isLt; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
