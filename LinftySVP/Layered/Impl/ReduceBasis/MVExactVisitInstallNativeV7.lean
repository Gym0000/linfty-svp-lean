import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallOperandsV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallJoinV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBankTrace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code virtual Aligned)

private theorem lentNativeInputs {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (dir wp cnt : ℕ) {v n : Memory} (al : Aligned v n)
    (h : Known (visitLentInputs l a.basis a.coeff dir wp cnt) n) :
    Known (SlidePlacedInstall.inputs l a dir wp cnt) v := by
  have hi := l.high
  have bp := l.basisHigh
  have zp := l.coeffHigh
  have move (x : ℕ) (large : 24<x) := (al.high_word large).symm
  simp only [visitLentInputs,visitWireOutputs,SlidePlacedInstall.inputs,SlidePlacedInstall.fields,
    SlidePlacedInstall.inputFields,SlideFrame.memoryFields,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,known_cons,known_nil,and_true,reg,field,scalar_holds] at h ⊢
  obtain ⟨pointer,cur,rows,rank,bs,zs,out,desc,dat,count,data,answer⟩ := h
  exact ⟨(al 3).symm.trans pointer,(move _ (by omega)).trans rows,(move _ (by omega)).trans rank,
    (move _ (by omega)).trans bs,(move _ (by omega)).trans zs,(move _ (by omega)).trans out,
    (move _ (by omega)).trans cur,(move _ (by omega)).trans desc,(move _ (by omega)).trans dat,
    (move _ (by omega)).trans count,fun i => (move (l.bp+i.val) (by omega)).trans (data i),
    fun i => (move (l.zp+i.val) (by omega)).trans (answer i)⟩

private theorem lentRenamedOutput {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (dir wp cnt : ℕ) {v n : Memory} (al : Aligned v n)
    (h : Known (SlidePlacedInstall.exit l a dir wp cnt) v) :
    Known (visitLentReturn l a.basis a.coeff dir wp cnt) n := by
  have hi := l.high
  have dst := l.outHigh
  simp only [SlidePlacedInstall.exit,visitLentReturn,known_cons,known_nil,and_true,reg,field,scalar_holds] at h ⊢
  obtain ⟨ptr,_,ops,peak,directory,data,count,tag,rest⟩ := h
  exact ⟨(al 3).trans ptr,(al.high_word (by omega)).trans ops,(al.high_word (by omega)).trans peak,
    (al.high_word (by omega)).trans directory,(al.high_word (by omega)).trans data,
    (al.high_word (by omega)).trans count,(al.high_word (by omega)).trans tag,
    fun i => (al.high_word (show 24<l.dst+i.val by omega)).trans (rest i)⟩

/-- Native placed-install semantics and its exact paid fee lift on a paired
execution. Its native entry has the original three borrowed pointers. -/
theorem visitLentInstall_of_phase {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d) (w : Window) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    ShortBank.Phase w (visitLentArea l) SlideProgram.install
      (Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount)) →
      VisitLentInstall w p B hp hj := by
  intro l a next phase n h
  let src := SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount
  have al := ConditionBank.virtual_aligned n
  have input : Known src (virtual n) := lentNativeInputs l a _ _ _ al h
  obtain ⟨v,z,k,original,installed,frame,agree⟩ := phase (virtual n) n input al
  obtain ⟨b,paid⟩ := SlidePlacedInstall.paid l a next.descriptor next.dataCursor next.childCount
  obtain ⟨v',j',st,fee,_,out⟩ := paid b.window b.fits_window _ input
  obtain rfl : v=v' := uniqueMemory original st
  exact ⟨z,k,installed,(unique_steps original st).le.trans fee,frame,lentRenamedOutput l a _ _ _ agree out⟩

/-- Sufficient remaining instruction-level obligations on the native placed
body. All tests refer to the actual source execution and caller window. -/
theorem visitLentInstall_of_accesses {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    let P := Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount)
    InstallWindow.Safety w SlideProgram.install P →
    ShortBank.Accesses w (visitLentArea l) SlideProgram.install P →
    VisitLentInstall w p B hp hj := by
  intro l a next P safe access
  have rows := ad.columns_le_rows
  have hs := reserve_local_cells m d (width B)
  have space := reserve_visit_work_room p B ad hp hj
  have endAt : reserveTop p B≤w.hi := fit.1
  have static : (lowered SlideProgram.install).size≤1024*4^4 := by decide +kernel
  have grow := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (show 4≤ m+d+2 by omega) 4)
  apply visitLentInstall_of_phase p B hp hj w
  exact ShortBank.phase_of_accesses (by omega) (by omega) safe access

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
