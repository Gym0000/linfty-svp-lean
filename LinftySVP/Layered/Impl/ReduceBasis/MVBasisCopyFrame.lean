import LinftySVP.Layered.Impl.ReduceBasis.MVBasisCopy
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.BasisCopy
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideInstall (Data)
open SlideWire (word)
open private setupRun from LinftySVP.Layered.Impl.ReduceBasis.MVBasisCopy

def bankWrites : Finset ℕ := {130,140,141,150,161,164,166,178,179,252,ctl}
def exactArea (q n : ℕ) := bankWrites ∪ Finset.Ico q (q+n)

private theorem resultOf {t D P Q u} (f : Fragment t D P Q) (h : P u) :
    ∃ v, Physical t u v ∧ SameOutside D u v ∧ Q v := by
  obtain ⟨b,go⟩ := f
  exact Physical.exists_result b (fun w fit => go w fit u h)

theorem narrow {m d} (B : Mat m d) (p q : ℕ) (hp : 257<p) (hq : 257<q)
    (sep : q≤p ∨ p+size m d≤q) {u : Memory} (src : Input B p q u) :
    ∃ v, Physical code u v ∧ SameOutside (exactArea q (size m d)) u v ∧ Output B q v := by
  obtain ⟨a,boot,_,pre⟩ := resultOf (setupRun B p q hp hq sep) src
  let setupStep := Physical.blockRun setup u (by simp [setup,Named.Op.lower])
  obtain rfl : a=evalBlock setup u := by
    obtain ⟨b,go⟩ := boot; obtain ⟨_,st,_⟩ := go b.window b.fits_window
    exact setupStep.memory st
  obtain ⟨b,copy,frame,_⟩ := resultOf (SlideCopy.run (word B) p q) pre.1
  let w := evalBlock finish b
  have endStep := Physical.blockRun finish b (by simp [finish,Named.Op.lower])
  let W := exactArea q (size m d)
  let sub {D : Finset ℕ} (s : D⊆bankWrites) : D⊆W := s.trans Finset.subset_union_left
  have aFrame : SameOutside W u (evalBlock setup u) :=
    (evalBlock_frame (d := {150,161,166,252}) (ops := setup) (m := u)
      (by simp [setup,writesIn,Named.Op.lower,bank,Op.writeAddress])).mono (sub (by decide))
  have bFrame : SlideCopy.area q (size m d)⊆W := Finset.union_subset_union (by decide) (by rfl)
  have finFrame : SameOutside W b w :=
    (evalBlock_frame (d := {150,161,164}) (ops := finish) (m := b)
      (by simp [finish,writesIn,Named.Op.lower,bank,Op.writeAddress])).mono (sub (by decide))
  have path : Physical code u w := boot.seq (copy.seq endStep)
  obtain ⟨budget,go⟩ := run B p q hp hq sep
  obtain ⟨v,j,st,_,_,out⟩ := go budget.window budget.fits_window u src
  exact ⟨w,path,(aFrame.trans (frame.mono bFrame)).trans finFrame,(path.memory st) ▸ out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.BasisCopy
