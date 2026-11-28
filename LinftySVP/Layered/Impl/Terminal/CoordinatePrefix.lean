import LinftySVP.Layered.Impl.Terminal.CoordinateBounds
import LinftySVP.Layered.Impl.Terminal.CoordinateMask

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Search.Terminal

def sumPrefix {n : ℕ} (c : Fin n → ℤ) (x z : Vec n) (i : ℕ) : Fraction :=
  ((List.finRange n).take i).foldl (fun r j => addCoordinate r (c j) (x j) (z j)) ⟨0,1⟩

def maskPrefix {n : ℕ} (ell : ℚ) (x : Vec n) (i : ℕ) : ℕ :=
  ((List.finRange n).take i).foldl (fun r j => Masks.push r (category (Model.inside ell) x j)) 0

theorem sum_next {n : ℕ} (c : Fin n → ℤ) (x z : Vec n) (j : Fin n) :
    sumPrefix c x z (j.val+1)=addCoordinate (sumPrefix c x z j.val) (c j) (x j) (z j) := by
  have valid : j.val < (List.finRange n).length := by simpa using j.isLt
  simp [sumPrefix,List.take_succ_eq_append_getElem valid,List.foldl_append]

theorem mask_next {n : ℕ} (ell : ℚ) (x : Vec n) (j : Fin n) :
    maskPrefix ell x (j.val+1)=2*maskPrefix ell x j.val+(category (Model.inside ell) x j).val := by
  have valid : j.val < (List.finRange n).length := by simpa using j.isLt
  simp [maskPrefix,List.take_succ_eq_append_getElem valid,List.foldl_append,Masks.push]

theorem sum_full {n : ℕ} (c : Fin n → ℤ) (x z : Vec n) : sumPrefix c x z n=accumulate c x z := by
  have eq : (List.finRange n).take n=List.finRange n := List.take_of_length_le (by simp)
  simp only [sumPrefix,accumulate,eq]

theorem mask_full {n : ℕ} (ell : ℚ) (x : Vec n) : maskPrefix ell x n=Masks.encode (category (Model.inside ell) x) := by
  have eq : (List.finRange n).take n=List.finRange n := List.take_of_length_le (by simp)
  simpa [maskPrefix,eq,List.ofFn_eq_map,List.foldl_map,Function.comp_def] using
    Masks.encode_fold (category (Model.inside ell) x) 0

theorem mask_small {n : ℕ} (ell : ℚ) (x : Vec n) (i : ℕ) (hi : i ≤ n) : maskPrefix ell x i < 2^i := by
  induction i with
  | zero => simp [maskPrefix]
  | succ i ih =>
    let j : Fin n := ⟨i,by omega⟩
    rw [mask_next ell x j,pow_succ]
    change 2*maskPrefix ell x i+(category (Model.inside ell) x j).val < 2^i*2; omega

theorem sum_fits (a : Input) (c : Fin a.n → ℤ) (x z : Vec a.n) (i : ℕ) (hi : i ≤ a.n)
    (coef : ∀ j, bits (c j) ≤ coefficientBits a) (xs : ∀ j, ratFits (x j) (payloadBits a))
    (zs : ∀ j, ratFits (z j) (payloadBits a)) : (sumPrefix c x z i).fits (rowBits a i) := by
  induction i with
  | zero => simp only [sumPrefix,List.take_zero,List.foldl_nil,Fraction.fits,rowBits,Nat.zero_mul,Nat.add_zero]; decide
  | succ i ih =>
    let j : Fin a.n := ⟨i,by omega⟩
    rw [sum_next c x z j]
    have width : rowBits a (i+1)=rowBits a i+2*payloadBits a+coefficientBits a+2 := by unfold rowBits; ring
    rw [width]; exact (products (ih (by omega)) (coef j) (xs j) (zs j)).next

end LinftySVP.Layered.Main.Impl.Terminal.Label
