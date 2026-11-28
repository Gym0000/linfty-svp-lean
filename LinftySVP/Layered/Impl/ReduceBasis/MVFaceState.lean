import LinftySVP.Layered.Impl.ReduceBasis.MVRatioPath
import LinftySVP.Layered.Impl.ReduceBasis.MVLedgerPath
import LinftySVP.Layered.Impl.ReduceBasis.MVFace
import LinftySVP.Layered.Impl.ReduceBasis.MVDyadic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def writes : Finset ℕ := locals 140 ∪ {154,216,217}
def visitWrites : Finset ℕ := (writes.erase 136).erase 137
theorem visit_sub : visitWrites⊆writes := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
theorem bank_sub : writes⊆locals 256 := by decide

structure Input {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp : ℕ) (v : Memory) : Prop where
  matrix : BasisAt B p s v
  point : PointAt v tp t
  pointPtr : v target.val=(tp : ℤ)
  listPtr : v facets.val=(vp : ℤ)
  listLen : v count.val=(V.length : ℤ)
  above : 257<vp
  vecs : ∀ i : Fin V.length, CoeffAt v (vp+i.val*d) V[i]
  basisWidth : v wb.val=(C5.width B : ℤ)
  pointWidth : v wt.val=(C5.pwidth t : ℤ)
  literals : Literals v

theorem Input.keep {m d B t V p s tp vp a b} (h : @Input m d B t V p s tp vp a)
    (f : SameOutside writes a b) : Input B t V p s tp vp b := by
  have data := f.mono bank_sub
  have above := h.matrix.above
  have mat : BasisAt B p s b :=
    ⟨(f _ (by decide)).trans h.matrix.height,(f _ (by decide)).trans h.matrix.columns,
     (f _ (by decide)).trans h.matrix.first,(f _ (by decide)).trans h.matrix.pitch,above,fun i j =>
      keepPair data (outside_data (by decide) (by omega)) (outside_data (by decide) (by omega)) (h.matrix.cell i j)⟩
  exact ⟨mat,h.point.keep (by decide) data,(f _ (by decide)).trans h.pointPtr,
    (f _ (by decide)).trans h.listPtr,(f _ (by decide)).trans h.listLen,h.above,
    fun i => (h.vecs i).keep (by decide) data,(f _ (by decide)).trans h.basisWidth,
    (f _ (by decide)).trans h.pointWidth,local_literals data h.literals⟩

structure Selected {d} (best : ℚ × Coeff d) (m : Memory) : Prop where
  ratioVal : Rational.Pair m 132 best.1
  vector : ∃ p : ℕ, m 134=(p : ℤ) ∧ CoeffAt m p best.2

theorem Selected.keep {d x a b D} (h : @Selected d x a) (f : SameOutside D a b) (bank : D⊆locals 256)
    (n : 132∉D) (den : 133∉D) (w : 134∉D) : Selected x b := by
  obtain ⟨p,v,rep⟩ := h.vector
  exact ⟨keepPair f n den h.ratioVal,p,(f _ w).trans v,rep.keep (by decide) (f.mono bank)⟩

def choose {d} (best : ℚ × Coeff d) (q : ℚ) (z : Coeff d) := if best.1<q then (q,z) else best
def chooseCode := qlt ratio metric (block (qmov ratio metric ++ [mov winner 138])) .skip
def chooseWrites : Finset ℕ := {47,48,49,132,133,134,ctl}

theorem choose_path {d} (best : ℚ × Coeff d) (q : ℚ) (z : Coeff d) (m : Memory) {ptr : ℕ}
    (old : Selected best m) (score : Rational.Pair m 108 q) (address : m 138=(ptr : ℤ))
    (candidate : CoeffAt m ptr z) (lit : Literals m) :
    ∃ v, Physical chooseCode m v ∧ SameOutside chooseWrites m v ∧ Selected (choose best q z) v := by
  let os : Ops := [.mul addr ratio (metric+1),.mul aux metric (ratio+1),.sub flag aux addr]
  let a := evalBlock os m
  obtain ⟨compare,go,fr⟩ := qlt_path (a := ratio) (b := metric) old.ratioVal score (by decide) (by decide)
    (by decide) (by decide)
  have fa := fr.mono (show ({47,48,49} : Finset ℕ)⊆chooseWrites by decide)
  by_cases lt : best.1<q
  · let copy := qmov ratio metric ++ [mov winner 138]
    have cp := Physical.blockRun copy a (by simp [copy,qmov,mov,Named.Op.lower])
    have yes := Physical.yes (r := flag) (b := (.skip : Text)) (compare.mpr lt) cp
    have fc : SameOutside chooseWrites a (evalBlock copy a) := evalBlock_frame (by
      simp [copy,ratio,winner,qmov,mov,writesIn,Named.Op.lower,bank,Op.writeAddress,chooseWrites])
    have zz := (fr 44 (by decide)).trans lit.1
    have nq := (fr 108 (by decide)).trans score.num
    have dq := (fr 109 (by decide)).trans score.den
    have aq := (fr 138 (by decide)).trans address
    change a 44=0 at zz
    change a 108=q.num at nq
    change a 109=(q.den : ℤ) at dq
    change a 138=(ptr : ℤ) at aq
    refine ⟨_,go.seq yes,fa.trans fc,?_⟩
    rw [choose,if_pos lt]
    refine ⟨?_,ptr,?_,candidate.keep (by decide : 256≤257) ((fa.trans fc).mono (by decide))⟩
    · constructor <;> simp [copy,ratio,winner,metric,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
        Finsupp.update_apply,zz,nq,dq]
    · simp [copy,ratio,winner,metric,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zz,aq]
  · have branch := Physical.no (r := flag) (a := block (qmov ratio metric ++ [mov winner 138]))
      (fun on => lt (compare.mp on)) (Physical.skip a)
    have f := (fr.mono (show ({47,48,49} : Finset ℕ)⊆({47,48,49,ctl} : Finset ℕ) by decide)).update (by decide : ctl∈({47,48,49,ctl} : Finset ℕ)) 1
    exact ⟨_,go.seq branch,f.mono (by decide),by
      rw [choose,if_neg lt]; exact old.keep f (by decide) (by decide) (by decide) (by decide)⟩

def absorb {m d} (B : Mat m d) (t : Point m) (r : Run (ℚ × Coeff d)) (z : Coeff d) :=
  r >>= fun best => arithmetic (width B+pwidth t+zwidth z) (choose best (faceRatio B t z) z)

theorem fold_run {α β : Type} (f : β → α → Run β) (xs : List α) (r : Run β) :
    xs.foldl (fun a i => a >>= fun x => f x i) r = r >>= fun x => xs.foldlM f x := by
  induction xs generalizing r with
  | nil => exact (Dyadic.right_unit r).symm
  | cons x xs ih => rw [List.foldl_cons,ih,Dyadic.assoc]; rfl

theorem fold_eq {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) :
    V.foldl (absorb B t) (pure (0,0))=C5.face B t V := by
  unfold absorb
  rw [fold_run,Dyadic.left_unit]
  rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
