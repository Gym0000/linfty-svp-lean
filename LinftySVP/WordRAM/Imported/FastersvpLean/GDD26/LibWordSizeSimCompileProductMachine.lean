import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileProductSetup
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileAtomic

/-! Named blocks and frames for the existing schoolbook program. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

def productMath : Block :=
  add 327 320 323 ⋙ add 327 (ptr 2) 327 ⋙ load 328 327 1 ⋙
  mul 329 322 326 ⋙ add 329 329 328 ⋙ add 329 329 324 ⋙
  raw [.mod (ar 328) (ar 329) (ar 137), .div (ar 324) (ar 329) (ar 137)]
    (by simp [Program.Deterministic])

def productColumn : Block := getDigit 326 1 323 ⋙ productMath ⋙ store 327 1 328 ⋙ inc 323
def productColumns : Block := loop (less 325 323 (len 1)) productColumn (ar 325)
def productRowFinish : Block :=
  add 327 320 (len 1) ⋙ add 327 (ptr 2) 327 ⋙ store 327 1 324 ⋙ inc 320
def productRow : Block :=
  getDigit 322 0 320 ⋙ set 323 0 ⋙ set 324 0 ⋙ productColumns ⋙ productRowFinish
def productRows : Block := loop (less 321 320 (len 0)) productRow (ar 321)

def productColumnRegs : Finset ℕ := {303, 304, 323, 324, 325, 326, 327, 328, 329}
def productColumnFrame (f n : ℕ) : Finset ℕ :=
  productColumnRegs.image ar ∪ (Finset.Ico f (f + n)).image (laneAddr 1)
def productRowFrame (f n : ℕ) : Finset ℕ :=
  {ar 320, ar 321, ar 322} ∪ productColumnFrame f n

theorem productColumnFrame_register (f n j : ℕ) (hj : j ∈ productColumnRegs) :
    ar j ∈ productColumnFrame f n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

theorem productColumnFrame_data {f n i : ℕ} (hi : i < n) :
    laneAddr 1 (f + i) ∈ productColumnFrame f n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f + i, Finset.mem_Ico.mpr (by omega), rfl⟩)

theorem productColumnFrame_off_register {f n j : ℕ} (hj : j ∉ productColumnRegs) :
    ar j ∉ productColumnFrame f n := by
  refine Finset.notMem_union.mpr ⟨?_, ?_⟩
  · rintro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact hj ((ar_eq_ar i j).mp he ▸ hi)
  · rintro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact ar_ne_lane j 1 i (by decide) he.symm

theorem productColumnFrame_sub (f n : ℕ) : productColumnFrame f n ⊆ arithFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    apply arithFrame_register
    simp only [productColumnRegs, Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (literalWrites_data (Finset.mem_Ico.mp hj)))

theorem productRowFrame_sub (f n : ℕ) : productRowFrame f n ⊆ arithFrame f n := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact arithFrame_register _ _ _ (by omega)
  · exact productColumnFrame_sub f n ha

theorem productRowFrame_off_register {f n j : ℕ} (hj : j < 300) :
    ar j ∉ productRowFrame f n := by
  refine Finset.notMem_union.mpr ⟨?_, productColumnFrame_off_register ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, ar_eq_ar, not_or]; omega
  · simp only [productColumnRegs, Finset.mem_insert, Finset.mem_singleton]; omega

structure ProductData (xs ys : List Bool) (vp vq f : ℕ) (M : Memory) : Prop where
  leftPtr : M (ar (ptr 0)) = vp
  leftLen : M (ar (len 0)) = xs.length
  leftDigits : DigitsAt 1 xs vp M
  rightPtr : M (ar (ptr 1)) = vq
  rightLen : M (ar (len 1)) = ys.length
  rightDigits : DigitsAt 1 ys vq M
  outPtr : M (ar (ptr 2)) = f
  one : M oneReg = 1
  two : M (ar 137) = 2

theorem ProductData.frame {xs ys vp vq f n M N} (h : ProductData xs ys vp vq f M)
    (hx : vp + xs.length ≤ f) (hy : vq + ys.length ≤ f)
    (hf : Outside (productRowFrame f n) M N) : ProductData xs ys vp vq f N := by
  have hr (j : ℕ) (hj : j < 300) : N (ar j) = M (ar j) :=
    hf _ (productRowFrame_off_register hj)
  have hf' : Outside (arithFrame f n) M N := fun a ha =>
    hf a (fun hm => ha (productRowFrame_sub f n hm))
  refine ⟨(hr _ (by decide)).trans h.leftPtr, (hr _ (by decide)).trans h.leftLen, ?_,
    (hr _ (by decide)).trans h.rightPtr, (hr _ (by decide)).trans h.rightLen, ?_,
    (hr _ (by decide)).trans h.outPtr,
    (hf' _ (arithFrame_off_one _ _)).trans h.one, (hr _ (by decide)).trans h.two⟩
  · intro i hi; rw [hf' _ (arithFrame_off_below (by omega))]; exact h.leftDigits i hi
  · intro i hi; rw [hf' _ (arithFrame_off_below (by omega))]; exact h.rightDigits i hi

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
