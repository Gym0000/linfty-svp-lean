import LinftySVP.Layered.Impl.Terminal.OccurrenceInputs

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination

private theorem vector_width {n B : ℕ} (v : Vec n) (width : ∀ z ∈ wordsV v, bits z ≤ B) (j : Fin n) : Label.ratFits (v j) B := by
  have word (z : ℤ) (mem : z ∈ wordsQ (v j)) := width z (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩)
  exact ⟨word _ (by simp [wordsQ]),word _ (by simp [wordsQ])⟩

structure Widths (x : ScanPacket) : Prop where
  scale : Label.ratFits x.grid.ell (payloadBits x.a)
  center : ∀ i, Label.ratFits (x.center i) (payloadBits x.a)
  rows : ∀ i j, Label.ratFits (value x i j) (payloadBits x.a)
  left : x.left.length.size ≤ payloadBits x.a
  total : x.total.size ≤ payloadBits x.a+1
  prime : x.grid.gamma.p.size ≤ payloadBits x.a

theorem widths (x : ScanPacket) (wide : x.req.widthOK) : Widths x := by
  have grid (j : ℤ) (h : j ∈ gridWords x.grid) := wide j
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
  have center (j : ℤ) (h : j ∈ wordsV x.center) := wide j (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
  have left (j : ℤ) (h : j ∈ listWords x.left) := wide j (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have right (j : ℤ) (h : j ∈ listWords x.right) := wide j (List.mem_append_left _ (List.mem_append_right _ h))
  have ell (j : ℤ) (h : j ∈ wordsQ x.grid.ell) := grid j (List.mem_append_left _ (List.mem_append_right _ h))
  have l := left _ (show (x.left.length : ℤ) ∈ listWords x.left from List.mem_cons_self)
  have r := right _ (show (x.right.length : ℤ) ∈ listWords x.right from List.mem_cons_self)
  have first := grid (x.grid.gamma.p : ℤ) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  refine ⟨⟨ell _ (by simp [wordsQ]),ell _ (by simp [wordsQ])⟩,vector_width _ center,?_,l,?_,first⟩
  · intro i j
    by_cases h : i.val < x.left.length
    · simp only [value,dif_pos h]
      exact vector_width _ (fun z hz => left z (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem h,hz⟩))) j
    · have idx := i.isLt; change i.val < x.left.length+x.right.length at idx
      have hi : i.val-x.left.length < x.right.length := by omega
      simp only [value,dif_neg h]
      exact vector_width _ (fun z hz => right z (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,hz⟩))) j
  · change bits ((x.left.length+x.right.length : ℕ):ℤ) ≤ _
    rw [Nat.cast_add]; exact Random.bits_add_le _ _ l r

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
