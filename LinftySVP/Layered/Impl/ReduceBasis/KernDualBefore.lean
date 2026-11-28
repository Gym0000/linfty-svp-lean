import LinftySVP.Layered.Impl.ReduceBasis.KernDualDebit
import LinftySVP.Layered.Impl.ReduceBasis.KernDualFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideDualMove Preprocessing FasterSVP.GDD26

theorem beforeP {m d W hist} (w : Window) (l : SlidePrimal.Layout m d hist) (B : Mat m d) (rank : FullColRank B)
    (lim : LLL.limit (work l) m d < w.hi) (mh : m<w.hi) (dh : d<w.hi) (D : DualWidths B W (w.env 0).width)
    (ww : firstWidth B ≤ (w.env 0).width) (fee : (arithmeticFee (firstWidth B)).size ≤ (w.env 0).width) :
    Top.PRule w (seqs beforeTexts) (beforeArea l) (initial l B) (before l B) (beforeFee l B) := by
  have top : work l < w.hi := by
    obtain ⟨base,change,extent⟩ := numericalRoom (work l) m d
    omega
  have rev := reverseP w B l.fp (work l) l.bp (Dpos l) (by dual_layout l) (by dual_layout l)
    ⟨⟨by dual_layout l,Or.inl l.basisEnd⟩,by dual_layout l⟩ (by dual_buf l) rank lim mh dh D
  apply reprice (beginDual l B)
  apply Top.beginP
  apply Top.advanceP rev
  · dual_num_reads l
  · exact Finset.subset_union_left
  apply Top.advanceP (firstDebitP w l B top mh dh ww fee)
  · dual_num_reads l
  · exact Finset.subset_union_right
  exact Top.finishP (by dual_num_reads l)

theorem beforePackedP {m d W hist} (w : Window) (l : SlidePrimal.Layout m d hist) (B : Mat m d) (rank : FullColRank B)
    (lim : LLL.limit (work l) m d < w.hi) (mh : m<w.hi) (dh : d<w.hi) (D : DualWidths B W (w.env 0).width)
    (ww : firstWidth B ≤ (w.env 0).width) (fee : (arithmeticFee (firstWidth B)).size ≤ (w.env 0).width) :
    Top.PFrag w (seqs beforeTexts) (beforeArea l) (SlideDualMove.ready l B)
      (fun v => SlideMemory.Known (before l B) v ∧ SlideDurable.Packed v hist l.desc l.data) (beforeFee l B) := by
  apply (beforeP w l B rank lim mh dh D ww fee).weaken (fun _ h => h.1) _ (fun _ h => h) le_rfl
  intro u v h fr out
  refine ⟨out,SlideDurable.keep fr ?_ h.2⟩
  intro i hi
  simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
  dual_num_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
