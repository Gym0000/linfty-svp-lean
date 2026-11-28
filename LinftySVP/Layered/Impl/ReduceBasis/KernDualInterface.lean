import LinftySVP.Layered.Impl.ReduceBasis.SlideDualFrameFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open SlideMemory (reg basis)

/-- Arithmetic operands of the Gram table, each triangular correction, and the final row copy. -/
structure DualWidths {m d : ℕ} (B : Mat m d) (W X : ℕ) : Prop where
  arithmetic : Kern.Widths m W X
  gram : Kern.GramWidth B W
  correction : ∀ i j, SlideDual.Operands B i j W
  save : ∀ r i, Rational.Width (dual B r i) X

theorem widthsOfData {m d X} (B : Mat m d) (full : FullColRank B)
    (wd : Kern.Widths m (SlideSizeBounds.dataWidth B) X) : DualWidths B (SlideSizeBounds.dataWidth B) X := by
  refine ⟨wd,(SlideSizeBounds.sizeOperands B full 0).gram,SlideDual.operands B full,?_⟩
  intro r i
  have hd := i.isLt
  let last : Fin d := ⟨d-1,by omega⟩
  have h := (SlideDual.operands B full i last).next r
  rw [show last.val+1=d by dsimp [last]; omega,SlideDual.prefix_full] at h
  exact Kern.width_mono h wd.le

/-- The physical output pointer and both words of each result entry survive. -/
abbrev DualRule (w : Window) {m d} (B : Mat m d) (rev num : Bool) (p : ℕ) :=
  Top.PRule w (SlideDual.code rev num) (SizePass.owned p m d)
    [reg 160 m,reg 161 d,reg 164 p,basis p B]
    [reg 173 (SizePass.baseR p m d),basis (SizePass.baseR p m d) (SlideDual.resultMatrix B rev num)]
    (SlideDual.arrayFee B)

theorem dualP_of_T (w : Window) {m d} (B : Mat m d) (rev num : Bool) (p : ℕ) (hp : 257<p)
    (full : FullColRank B) {out : Store}
    (safe : Kern2.TPath w.hi (w.env 0).width (SlideDual.code rev num)
      ((SizePass.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (SlideDual.inputGrid B)) out) :
    DualRule w B rev num p := by
  apply Kern2.paidP (SlideMemory.dualRegsPaid B rev num p hp full)
  intro u src
  obtain ⟨hm,hd,ptr,data,_⟩ := src
  exact safe.safe w le_rfl le_rfl u (SlideArray.dual hp B u ((SlideMemory.scalar_holds ..).mp hm)
    ((SlideMemory.scalar_holds ..).mp hd) ((SlideMemory.scalar_holds ..).mp ptr) (SlideWire.toPairs _ _ _ data))

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
