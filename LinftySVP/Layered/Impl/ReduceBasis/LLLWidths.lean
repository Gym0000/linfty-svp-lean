import LinftySVP.Layered.Impl.ReduceBasis.LLLIteration
import LinftySVP.Layered.Impl.ReduceBasis.LLLWidth

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def ShapeSlot (b : Port) := b.val≤14 ∨ (23≤b.val ∧ b.val≤28) ∨ b=34 ∨ b=35
def Shape (p m d : ℕ) (h : Headers) := ∀ b, ShapeSlot b → h b=headers p m d b

theorem Shape.initial (p m d : ℕ) : Shape p m d (headers p m d) := fun _ _ => rfl
theorem Shape.set {p m d h} (s : Shape p m d h) (q : Port) (free : ¬ShapeSlot q) (z : ℤ) :
    Shape p m d (Function.update h q (some z)) := by
  intro b hb; have ne : b≠q := fun eq => free (eq ▸ hb)
  simpa [ne] using s b hb
theorem Shape.static {p m d h} (s : Shape p m d h) : Static p m d h := by
  let v := Static.initial p m d
  exact ⟨⟨⟨(s 0 (by simp [ShapeSlot])).trans v.n,(s 1 (by simp [ShapeSlot])).trans v.rank,(s 2 (by simp [ShapeSlot])).trans v.stride,(s 3 (by simp [ShapeSlot])).trans v.zero,(s 4 (by simp [ShapeSlot])).trans v.basis,(s 5 (by simp [ShapeSlot])).trans v.star,(s 6 (by simp [ShapeSlot])).trans v.square,(s 7 (by simp [ShapeSlot])).trans v.vec,(s 8 (by simp [ShapeSlot])).trans v.q,(s 9 (by simp [ShapeSlot])).trans v.t,(s 10 (by simp [ShapeSlot])).trans v.two⟩,(s 11 (by simp [ShapeSlot])).trans v.co,(s 12 (by simp [ShapeSlot])).trans v.ch,(s 13 (by simp [ShapeSlot])).trans v.out,(s 14 (by simp [ShapeSlot])).trans v.threshold⟩,(s 34 (by simp [ShapeSlot])).trans v.u,(s 35 (by simp [ShapeSlot])).trans v.v⟩
theorem Shape.cache {p m d h} (s : Shape p m d h) : LLLCache.Static p m d (cacheBase p m d) h := by
  exact ⟨s.static.toStatic,s 23 (by simp [ShapeSlot]),s 24 (by simp [ShapeSlot]),s 25 (by simp [ShapeSlot]),s 26 (by simp [ShapeSlot]),s 27 (by simp [ShapeSlot]),s 28 (by simp [ShapeSlot])⟩
theorem Static.move {p m d h g} (s : Static p m d h) (eq : Agrees h g) : Static p m d g := by
  exact ⟨⟨⟨(eq 0 (by simp [Fixed])).trans s.n,(eq 1 (by simp [Fixed])).trans s.rank,(eq 2 (by simp [Fixed])).trans s.stride,(eq 3 (by simp [Fixed])).trans s.zero,(eq 4 (by simp [Fixed])).trans s.basis,(eq 5 (by simp [Fixed])).trans s.star,(eq 6 (by simp [Fixed])).trans s.square,(eq 7 (by simp [Fixed])).trans s.vec,(eq 8 (by simp [Fixed])).trans s.q,(eq 9 (by simp [Fixed])).trans s.t,(eq 10 (by simp [Fixed])).trans s.two⟩,(eq 11 (by simp [Fixed])).trans s.co,(eq 12 (by simp [Fixed])).trans s.ch,(eq 13 (by simp [Fixed])).trans s.out,(eq 14 (by simp [Fixed])).trans s.threshold⟩,(eq 34 (by simp [Fixed])).trans s.u,(eq 35 (by simp [Fixed])).trans s.v⟩

def basisWidth := widthCode Gram.rows (Gram.elem (Gram.basisCol 16) 20)
def changeWidth := widthCode SizePass.rankRows (Gram.elem (uCol 16) 20)

theorem basisWidthPath {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (a : StateData m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none) :
    let l := layout p m d hp bg
    Nonempty (Path basisWidth (l.store h a.grid) (l.store (Function.update h 50 (some (width a.gram.basis : ℤ))) a.grid)) := by
  intro l
  apply widthPath l h a.grid Gram.rows _ a.gram.basis _ (by simp [EntrySafe,Gram.elem,Gram.basisCol,uCol]) rfl rfl (by decide) s.n s.rank fr fc empty
  intro g i j same ri cj
  let gs := (s.move same).toStatic
  let loc := ((gs.basisAt (hp := hp) (bg := fun _ => none) ri cj).left (SizePass.extra p m d hp (fun _ => none))
    (SizePass.separated hp _)).left (auxLayout p m d hp bg) (separated hp bg)
  exact ⟨_,loc,rfl⟩

theorem transpose_width {d} (A : Mat d d) : width A.transpose=width A := by
  simp only [C5.width,Encoding.size_eq_sum,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem changeWidthPath {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (a : StateData m d)
    (U : Change d) (stored : ∀ i j, a.u i j=some (U i j : ℚ))
    (fr : Gram.Free SizePass.rankRows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none) :
    let l := layout p m d hp bg
    Nonempty (Path changeWidth (l.store h a.grid) (l.store (Function.update h 50 (some (width (intMatrixRat U) : ℤ))) a.grid)) := by
  intro l; rw [← transpose_width (intMatrixRat U)]
  apply widthPath l h a.grid SizePass.rankRows _ (intMatrixRat U).transpose _ (by simp [EntrySafe,Gram.elem,Gram.basisCol,uCol]) rfl rfl
    (by decide) s.rank s.rank fr fc empty
  intro g i j same ri cj
  exact ⟨_,(s.move same).uAt (hp := hp) (bg := bg) cj ri,stored j i⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
