import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInvokeResumeV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitNumericalV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def visitLentArea {m r} (l : SlidePlacedInstall.Layout m r) :=
  Face.bankArea ∪ Finset.Ico l.fp (l.fp+80) ∪ Finset.Ico l.base (SlideInstall.ceiling l.work m r) ∪
    Finset.Ico l.dst (l.dst+2*(r*r))

def visitLentInputs {m r} (l : SlidePlacedInstall.Layout m r) (D : Mat m r) (z : Coeff r) (dir wp cnt : ℕ) :=
  [reg 14 l.fp,field l.fp 11 l.base]++visitWireOutputs l.fp m r l.bp l.zp l.dst dir wp cnt++
    [SlideMemory.basis l.bp D,coeff l.zp z]
def visitLentReturn {m r} (l : SlidePlacedInstall.Layout m r) (D : Mat m r) (z : Coeff r) (dir wp cnt : ℕ) :=
  let I := C5.install D z
  [reg 14 l.fp,field l.fp 12 I.localOps,field l.fp 13 I.peak,field l.fp 14 dir,field l.fp 15 wp,
    field l.fp 16 cnt,field l.fp 17 0,change l.dst I.out]

def VisitLentInstall {m d} (w : Window) (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d) :=
  let l := visitInstallLayout p B hp hj
  let D := visitDual B j
  let z := (childRun D).out
  let cur := visitLayouts B (p+2*m*d) (j+1)
  let a : SlidePort.Args m (d-j) := {basis := D,coeff := z}
  Top.PRule w (code SlideProgram.install) (visitLentArea l) (visitLentInputs l D z cur.descriptor cur.dataCursor cur.childCount)
    (visitLentReturn l D z cur.descriptor cur.dataCursor cur.childCount) (SlidePlacedInstall.fee l a)

def visitInvokeArea {m r} (fp : ℕ) (l : SlidePlacedInstall.Layout m r) :=
  visitInvokePrepareArea l.fp ∪ visitLentArea l ∪ visitInvokeResumeArea fp

def visitInvokeArgs {m r} (fp old pk dir wp cnt : ℕ) (l : SlidePlacedInstall.Layout m r) (D : Mat m r) (z : Coeff r) :=
  visitInvokeCaller fp l.fp m r l.bp l.zp l.dst dir wp cnt ++
    [field fp 12 old,field fp 13 pk,SlideMemory.basis l.bp D,coeff l.zp z]

local macro "lent_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitInvokePrepareArea,visitLentArea,visitInvokeResumeArea,visitInvokeArea,
    SlidePlacedInstall.Layout.base,Face.bankArea,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico] at *; omega))
local macro "lent_reads" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitInvokeArgs,visitInvokeCaller,visitInvokePrepared,visitSavedFields,
    visitWireInputs,visitWireOutputs,visitLentInputs,visitLentReturn,visitInvokeReturnInput,visitInvokeResumed,
    initialControls,List.cons_append,List.nil_append]
   slide_read_sources
   all_goals first
     | (apply (park_scalar ..).mpr; lent_bounds)
     | (apply park_plane; intro i lo hi; lent_bounds)
     | (apply parkCoeff; intro i lo hi; lent_bounds)))

/-- The real eight argument writes and the complete return wrapper in the
conditioner bank, with the callee confined below the parked register block
or above the frame. -/
theorem visitInvokeWithBody (w : Window) {m r} (l : SlidePlacedInstall.Layout m r) (D : Mat m r) (z : Coeff r)
    (fp old pk dir wp cnt : ℕ) (hf : 257<fp) (sep : fp+96≤l.fp) (dstLow : fp+96≤l.dst)
    (room : l.fp+96<w.hi) (mh : m<w.hi) (rh : r<w.hi) (ih : dir<w.hi) (wh : wp<w.hi) (ch : cnt<w.hi)
    (bill : (old+(C5.install D z).localOps).size≤(w.env 0).width)
    (peak : (max pk (C5.install D z).peak).size≤(w.env 0).width) {price : ℕ}
    (body : Top.PRule w (code SlideProgram.install) (visitLentArea l) (visitLentInputs l D z dir wp cnt)
      (visitLentReturn l D z dir wp cnt) price) :
    let I := C5.install D z
    Top.PRule w (code visitInstallCall) (visitInvokeArea fp l) (visitInvokeArgs fp old pk dir wp cnt l D z)
      (change l.dst I.out::visitInvokeResumed fp old pk I.localOps I.peak dir wp cnt) (79+(price+63)) := by
  intro I
  let wires := visitWires m r l.bp l.zp l.dst dir wp cnt
  let prep := SlideInvoke.transferTexts wires
  let rest := code (seqs (SlideInvoke.resumeTexts false))
  have lb := l.basisHigh
  have lz := l.coeffHigh
  have eb := l.basisEnd
  have ez := l.coeffEnd
  have ed := l.outEnd
  have pre := visitInvokePrepare w fp l.fp m r l.bp l.zp l.dst dir wp cnt hf sep room mh rh
    (by omega) (by omega) (by omega) ih wh ch
  have ret := visitInvokeResume w fp l.fp old pk I.localOps I.peak dir wp cnt hf sep room ih wh ch bill peak
  change Top.PRule w (seqs (prep.map code)) _ _ _ _ at pre
  change Top.PRule w rest _ _ _ _ at ret
  unfold visitInstallCall
  rw [←(SlideInvoke.codeAt SlideProgram.install _ wires false (rfl))]
  change Top.PRule w (SlideLink.before (prep.map code) (.seq (code SlideProgram.install) rest)) _ _ _ _
  apply Top.beginP
  apply Top.advanceListP pre
  · lent_reads
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply Top.advanceP body
  · lent_reads
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply Top.lastP ret
  · lent_reads
  · exact Finset.subset_union_right
  · lent_reads

theorem visitDirectoryRoom {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :
    let l := visitLayouts B (p+2*m*d) j
    l.descriptor≤l.cursor ∧ l.dataCursor≤l.cursor ∧ l.childCount≤l.cursor := by
  induction j with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ j ih =>
    let l := visitLayouts B (p+2*m*d) j
    let cur := visitWork p B j
    let q := visitNode p B (j+1)
    let r := d-j
    have h := visitTailPlaneOrder p B j
    have lo := visit_work_fresh p B j
    have cap : cur≤q := h.beforeChild
    change l.cursor+3≤cur at lo
    change l.descriptor≤l.cursor ∧ l.dataCursor≤l.cursor ∧ l.childCount≤l.cursor at ih
    change (if r<4 then cur+5 else l.descriptor)≤q ∧ (if r<4 then askWork cur m r else l.dataCursor)≤q ∧
      (if r<4 then 1 else l.childCount)≤q
    by_cases small : r<4
    · have eq : q=askWork cur m r := by change (if r<4 then _ else _)=_; exact ite_eq_left small
      simp only [small,ite_true,eq,askWork]; omega
    · simp only [small,ite_false]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
