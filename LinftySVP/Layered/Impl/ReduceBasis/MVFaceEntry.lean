import LinftySVP.Layered.Impl.ReduceBasis.MVFaceFold
import LinftySVP.Layered.Impl.ReduceBasis.MVBasisWidth
import LinftySVP.Layered.Impl.ReduceBasis.MVRank
import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows
import LinftySVP.Layered.Impl.ReduceBasis.MVLedgerPath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
open Algorithm Structured Kit C5 ArrayKernel MVTrace
set_option maxRecDepth 12000

def bankArea : Finset ℕ := Finset.Ico 10 257

structure Raw {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp : ℕ) (v : Memory) : Prop where
  matrix : BasisAt B p s v
  point : PointAt v tp t
  pointPtr : v target.val=(tp : ℤ)
  listPtr : v facets.val=(vp : ℤ)
  listLen : v count.val=(V.length : ℤ)
  above : 257<vp
  vecs : ∀ i : Fin V.length, CoeffAt v (vp+i.val*d) V[i]

theorem Raw.keep {m d B t V p s tp vp a b D} (raw : @Raw m d B t V p s tp vp a) (f : SameOutside D a b)
    (bank : D⊆bankArea) (regs : ∀ i∈({160,161,162,164,165,166,167} : Finset ℕ), i∉D) :
    Raw B t V p s tp vp b := by
  have high (i : ℕ) (h : 257 < i) := f i (fun eq => by have := bank eq; simp [bankArea] at this; omega)
  have ba := raw.matrix.above
  have keepP (i : ℕ) (q : ℚ) (hi : 257 < i) (old : Rational.Pair a i q) : Rational.Pair b i q :=
    ⟨(high _ hi).trans old.num,(high _ (by omega)).trans old.den⟩
  have mat : BasisAt B p s b := ⟨(f _ (regs _ (by decide))).trans raw.matrix.height,
    (f _ (regs _ (by decide))).trans raw.matrix.columns,(f _ (regs _ (by decide))).trans raw.matrix.first,
    (f _ (regs _ (by decide))).trans raw.matrix.pitch,ba,fun i j => keepP _ _ (by omega) (raw.matrix.cell i j)⟩
  refine ⟨mat,?_,(f _ (regs _ (by decide))).trans raw.pointPtr,(f _ (regs _ (by decide))).trans raw.listPtr,
    (f _ (regs _ (by decide))).trans raw.listLen,raw.above,?_⟩
  · rcases raw.point with h|⟨hp,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp,fun i => keepP _ _ (by omega) (e i)⟩
  · intro i
    rcases raw.vecs i with h|⟨hp,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨hp,fun j => (high _ (by omega)).trans (e j)⟩

def setupWrites : Finset ℕ := widthWrites ∪ (insert wt.val (locals 67))
theorem dimensions_path {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) {p s tp vp v}
    (raw : Raw B t V p s tp vp v) (lit : Literals v) :
    ∃ a, Physical dimensions v a ∧ SameOutside setupWrites v a ∧ Input B t V p s tp vp a := by
  obtain ⟨a,first,fr,wb0⟩ := basisWidth_path B p s v raw.matrix lit
  have ra := raw.keep fr (by decide) (by decide)
  have la := local_literals (fr.mono (show widthWrites⊆locals 153 by decide)) lit
  obtain ⟨b,next,fb,wt0⟩ := pointWidth_path t target wt tp a (by decide) (by decide) (by decide)
    (by decide) la ra.matrix.height ra.pointPtr ra.point
  have two := (fr.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)
  have r := raw.keep two (by decide : setupWrites⊆bankArea) (by decide)
  have l := local_literals (two.mono (show setupWrites⊆locals 154 by decide)) lit
  exact ⟨b,first.seq next,two,r.matrix,r.point,r.pointPtr,r.listPtr,r.listLen,r.above,r.vecs,
    (fb wb.val (by decide)).trans wb0,wt0,l⟩

theorem init_path (v : Memory) :
    ∃ a b, Physical constants v a ∧ Physical initLedger a b ∧
      SameOutside {44,45,46,216,217} v b ∧ Literals b ∧ Ledger b 0 0 := by
  let os : Ops := [.const zero 0,.const one 1,.const two 2]
  let bs : Ops := [.const ledger 0,.const peak 0]
  let a := evalBlock os v
  have y := Physical.blockRun bs a (by simp [bs,Named.Op.lower])
  have f := evalBlock_frame (d := ({44,45,46,216,217} : Finset ℕ)) (m := v) (ops := os)
    (by simp [os,zero,one,two,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have g := evalBlock_frame (d := ({44,45,46,216,217} : Finset ℕ)) (m := a) (ops := bs)
    (by simp [bs,ledger,peak,writesIn,Named.Op.lower,bank,Op.writeAddress])
  refine ⟨a,_,Physical.blockRun os v (by simp [os,Named.Op.lower]),y,f.trans g,?_,?_⟩
  · simp [Literals,a,bs,os,ledger,peak,zero,one,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  · constructor <;> simp [bs,ledger,peak,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
