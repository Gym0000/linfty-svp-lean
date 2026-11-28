import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallBuffers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (MatrixRoom Buffer reg field basis coeff change Known Rule)

def multiplicationRoom {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) : MatrixRoom m d :=
  let cp := SlidePort.scratchBase fp a .install
  let b := SlidePort.basisBase fp
  let u := fullChange cp d
  let x := changedBasis cp d
  let w := bufferStart cp m d
  have fsize : SlideCalls.frameWords=96 := rfl
  have ⟨f,s,z,o⟩ := seedRoom a fp
  have ⟨c,xp,tp,lp,ep,wp⟩ := offsets cp m d
  ⟨fp,b,u,x,w,hp,by dsimp [w]; omega,
    ⟨by dsimp [b]; omega,Or.inr f⟩,
    ⟨by dsimp [u,cp] at *; omega,Or.inr (by dsimp [u,cp] at *; omega)⟩,
    ⟨by dsimp [x,cp] at *; omega,Or.inr (by dsimp [x,cp] at *; omega)⟩,
    by dsimp [b,w,cp] at *; omega,by dsimp [u,w]; omega,by dsimp [x,w]; omega⟩

def projectionTexts := [SlideMatrices.applyChange 0 1 2 20 21,SlideMatrices.blockMatrix 0 1 21 41 18 22]

def projectionArea {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :=
  let cp := SlidePort.scratchBase fp a .install
  SlideMemory.applyArea (multiplicationRoom a fp hp) ∪
    SlideMemory.blockArea fp (bufferStart cp m d) m d (d-1) (projectedBasis cp m d)

def projected {m d} (a : SlidePort.Args m d) (fp : ℕ) :=
  let cp := SlidePort.scratchBase fp a .install
  let A := C5.applyChange a.basis (C5.completion a.coeff)
  [basis (changedBasis cp d) A,basis (projectedBasis cp m d) (C5.block A 1 (d-1))] ++ active a fp

private theorem coeff_park {d} (z : Coeff d) (p : ℕ) {D : Finset ℕ}
    (free : ∀ i, p ≤ i → i<p+d → i∉D) : SlideMemory.Parked D (coeff p z) :=
  fun i => free _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
