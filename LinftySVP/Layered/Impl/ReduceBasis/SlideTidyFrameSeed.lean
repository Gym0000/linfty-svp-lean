import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidyFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (Words facts)
open SlideFrame (At)
open SlideInstall (Local Data)
open SlideWire (word changeGrid)
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

private theorem packed {m d} (A : Mat m d) (p : ℕ) (s : Words) (i : Fin m) (j : Fin d)
    (b : Fin 2) :
    (putAt s p (basisData A))[p+2*(i.val*d+j.val)+b.val]?=(qs (A i j))[b.val]? := by
  let k := i.val*(d*2)+(j.val*2+b.val)
  have eq := Plane.basis_word A i j b
  have ok : k < (basisData A).length := by
    have ix := Gram.index_lt i j; have bit := b.isLt; rw [Plane.basis_length]; dsimp [k]; nlinarith
  rw [show p+2*(i.val*d+j.val)+b.val=p+k by dsimp [k]; ring,Plane.put_inside _ _ _ ok,←eq]
  exact (List.getElem?_eq_getElem ok).symm

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidyFrame
