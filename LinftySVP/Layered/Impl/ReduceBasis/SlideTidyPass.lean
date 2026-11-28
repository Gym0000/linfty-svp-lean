import LinftySVP.Layered.Impl.ReduceBasis.SlideApply
import LinftySVP.Layered.Proofs.C5.Slide

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def changeBasis : Text := .seq SlideApply.code LLL.copyBasis
def reduceChange : Text := .seq SizePass.code (.seq LLL.multiply LLL.copyU)

variable {p m d} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => LLL.layout p m d hp bg

theorem keepInputs (a : LLL.StateData m d) (B : Mat m d) (U : Change d)
    (basis : a.gram.basis=B) (data : ∀ i j, a.u i j=some (U i j : ℚ)) :
    ∀ k q, (LLL.initialData B U).grid k=some q → a.grid k=some q := by
  intro k q hq
  rcases k with (k|k)|k
  · cases k with
    | basis i j =>
      change some (B i j)=some q at hq
      change some (a.gram.basis i j)=some q
      rw [basis]; exact hq
    | _ => contradiction
  · cases k <;> simp [LLL.initialData,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hq
  · cases k with
    | current i j => exact (data i j).trans hq
    | _ => contradiction

theorem changeBasisPath (s : LLL.Static p m d h) (B : Mat m d) (U : Change d)
    (fc : Gram.Free Gram.cols h) (fr : Gram.Free Gram.rows h) (fresh : h 30=none ∧ h 31=none) :
    Nonempty (Row L h changeBasis (LLL.initialData B U).grid (LLL.initialData (applyChange B U) U).grid) := by
  let a := LLL.initialData B U
  let A := applyChange B U
  let b := {a with tables := {a.tables with output := fun j r => some (A r j)}}
  obtain ⟨mul⟩ := SlideApply.path (hp := hp) (bg := bg) s a U (fun _ _ => rfl) fc fr fresh
  obtain ⟨copy⟩ := LLL.copyBasisPath (hp := hp) (bg := bg) s b A (fun _ _ => rfl) fc fr
  refine ⟨(mul.seq copy).weaken ?_⟩
  apply Gram.grid_le
  exact keepInputs _ _ _ rfl (fun _ _ => rfl)

theorem reduceChangePath (s : LLL.Static p m d h) (A : Mat m d) (U : Change d)
    (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) :
    Nonempty (Row L h reduceChange (LLL.initialData A U).grid (LLL.initialData A (LLL.updated A U)).grid) := by
  let a := LLL.sizedData A U
  let V := LLL.updated A U
  let b := {a with v := fun i j => some (V i j : ℚ)}
  obtain ⟨size⟩ := LLL.reduce hp bg s A U fc fp fr
  obtain ⟨mul⟩ := LLL.transformPath (hp := hp) (bg := bg) s a U (sizeReductionChange A 0) (fun _ _ => rfl)
    (by intro i j; simp [a,LLL.sizedData,SizePass.stage]) fc fr
  obtain ⟨copy⟩ := LLL.copyUPath (hp := hp) (bg := bg) s b V (fun _ _ => rfl) fc fr
  refine ⟨(size.seq (mul.seq copy)).weaken ?_⟩
  apply Gram.grid_le
  exact keepInputs _ _ _ rfl (fun _ _ => rfl)

def sumHeaders (p m d w : ℕ) : Headers := Function.update (LLL.headers p m d) 60 (some (w : ℤ))

theorem sumStatic (p m d w : ℕ) : LLL.Static p m d (sumHeaders p m d w) :=
  ((LLL.Shape.initial p m d).set 60 (by simp [LLL.ShapeSlot]) (w : ℤ)).static

def measure (t : Text) : Text := .seq t (ArrayKernel.arithmetic [.add 60 60 50])

theorem measurePath {K : Type} {t : Text} {p m d w n : ℕ} (l : Layout K) (a : Grid K)
    (measured : Nonempty (Path t (l.store (sumHeaders p m d w) a)
      (l.store (Function.update (sumHeaders p m d w) 50 (some (n : ℤ))) a))) :
    Nonempty (Path (measure t) (l.store (sumHeaders p m d w) a) (l.store (sumHeaders p m d (w+n)) a)) := by
  obtain ⟨f⟩ := measured
  let g := Function.update (sumHeaders p m d w) (50 : Port) (some (n : ℤ))
  obtain ⟨add⟩ := arithPath l a [.add 60 60 50] g (by simp [defined,Arith.ready,g,sumHeaders])
  refine ⟨(f.seq add).weaken (headers_inc _ _ ?_)⟩
  intro b z hz
  by_cases b₁ : b=60 <;> by_cases b₂ : b=50
  all_goals simp_all [result,Arith.update,Arith.val,Arith.dst,g,sumHeaders,Function.update_apply,
    LLL.headers,SizePass.headers,Gram.headers]

theorem measureB (B : Mat m d) (U : Change d) (w : ℕ) :
    let a := (LLL.initialData B U).grid
    Nonempty (Path (measure LLL.basisWidth) ((L).store (sumHeaders p m d w) a)
      ((L).store (sumHeaders p m d (w+width B)) a)) := by
  intro a
  apply measurePath
  exact LLL.basisWidthPath hp bg (sumStatic p m d w) (LLL.initialData B U) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem measureU (B : Mat m d) (U : Change d) (w : ℕ) :
    let a := (LLL.initialData B U).grid
    Nonempty (Path (measure LLL.changeWidth) ((L).store (sumHeaders p m d w) a)
      ((L).store (sumHeaders p m d (w+width (intMatrixRat U))) a)) := by
  intro a
  apply measurePath
  exact LLL.changeWidthPath hp bg (sumStatic p m d w) (LLL.initialData B U) U (fun _ _ => rfl)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTidy
