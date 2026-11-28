import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitLentInstallV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

/-- Fields entering install whose provenance is the original caller or the
projection. The answer, ledgers and durable group are recovered separately
from the committed return. -/
def visitRetainedFields {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let a := visitPlanesAt p B j
  visitCarryFields p B j++[field fp 19 a.projected,field fp 20 a.dual,field fp 22 a.install,
    field fp 23 a.returned,field fp 24 a.lifted,field fp 25 a.reduced,field fp 26 a.combined,field fp 27 a.embedded,
    SlideMemory.basis a.projected (visitProjectedBasis B j),SlideMemory.basis a.dual (visitDual B j),
    change (fp+96) (conditionPrefix B j).out]

def VisitCallerArrival {m d} (w : Window) (p : ℕ) (B : Mat m d) (j : ℕ) :=
  ∀ u, VisitInstallInput w p B j u → Known (visitRetainedFields p B j) u

theorem visitInvokeHistory {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) {j : ℕ} (hj : j < d)
    {w : Window} {u v : Memory} (entry : VisitInstallInput w p B j u)
    (fr : SameOutside (visitInvokeArea (p+2*m*d) (visitInstallLayout p B hp hj)) u v) :
    let c := visitRecord p B j
    ClosedChunk.Stored 0 (visitLayouts B (p+2*m*d) (j+1)).chunks v ∧ DurableDir (visitWork p B j) c.stop c.directory c.queries v := by
  intro c
  let fp := p+2*m*d
  let n := visitNode p B j
  let q := visitNode p B (j+1)
  let a := visitPlanesAt p B j
  let cs := (visitLayouts B fp j).chunks
  have low := (visitLayouts_ok B fp j hj.le).cursor
  change firstScratch fp d ≤ n at low
  have fs : fp+96 ≤ firstScratch fp d := Nat.le_add_right ..
  have rule : TailPlaneOrder a n m d (d-j) q := visitTailPlaneOrder p B j
  obtain ⟨x₀,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,stop⟩ := rule
  have eq (i : ℕ) (lo : firstScratch fp d ≤ i) (hi : i < q) (gap : i < a.install ∨ a.returned ≤ i) : v i=u i := by
    apply fr
    change i∉({14,151,152,155} ∪ Finset.Ico q (q+87)) ∪
      (Face.bankArea ∪ Finset.Ico q (q+80) ∪ Finset.Ico (q+96) _ ∪ Finset.Ico a.install (a.install+2*((d-j)*(d-j)))) ∪
      (Face.bankArea ∪ Finset.Ico (fp+12) (fp+17))
    simp [Face.bankArea]; omega
  have before (i : ℕ) (lo : firstScratch fp d ≤ i) (hi : i < n+3) := eq i lo (by omega) (by omega)
  have record : DurableDir (visitWork p B j) c.stop c.directory c.queries v := by
    apply DurableDir.keep ((visitCommittedAnswer p B hp hj entry).2)
    intro i lo hi
    change a.stop ≤ i at lo
    change i < q at hi
    exact eq i (by omega) hi (by omega)
  refine ⟨?_,record⟩
  have old : ClosedChunk.Stored 0 (c::cs) u := entry.1.1
  obtain ⟨prev,_,endAt,_,_⟩ := ((visitLayouts_ok B fp (j+1) (by omega)).ordered)
  change ClosedChunk.frontier (firstScratch fp d) cs ≤ n at endAt
  change ClosedChunk.Stored c.node cs v ∧ Known (c.words 0) v ∧ DurableDir (c.node+3) c.stop c.directory c.queries v
  refine ⟨ClosedChunk.keep prev old.1 (fun i lo hi => before i lo (by omega)),?_,
    fun z same => record z (fun i lo hi => same i (by change a.stop ≤ i at lo; change n+3 ≤ i; omega) hi)⟩
  have fields := old.2.1
  change Known [field n 0 0,field n 1 c.directory,field n 2 c.queries.length] u at fields
  change Known [field n 0 0,field n 1 c.directory,field n 2 c.queries.length] v
  simp only [known_cons,known_nil,and_true,field,scalar_holds,Nat.add_zero] at fields ⊢
  exact ⟨(before _ low (by omega)).trans fields.1,(before _ (by omega) (by omega)).trans fields.2.1,
    (before _ (by omega) (by omega)).trans fields.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
