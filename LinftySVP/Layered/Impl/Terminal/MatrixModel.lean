import LinftySVP.Layered.Impl.Terminal.MatrixTape

/-! The original determinant and every unit-column replacement use the same
two-buffer fill. This identifies its words with Bird's row-major array. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Model Kit Prime.Prepare

def selector {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1

def matrix (a : Input) (j : Fin a.n) : Option (Fin a.n) → Matrix (Fin a.n) (Fin a.n) ℤ
  | none => integers a.B
  | some i => (integers a.B).updateCol j (Pi.single i 1)

def flat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Array ℤ := Array.ofFn fun i : Fin (n*n) => A i.divNat i.modNat
theorem flat_size {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : (flat A).size=n*n := by simp [flat]
theorem flat_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix.ofArray (flat A) (flat_size A)=A :=
  Matrix.ofArray_ofFn _

private theorem array_read {n : ℕ} {A : Array ℤ} (size : A.size=n*n) (i j : Fin n) :
    BirdDet.get n A i.val j.val = Matrix.ofArray A size i j := by
  rw [Matrix.ofArray_eq_of_getD,BirdDet.get_eq]; rfl

theorem matrix_bound (a : Input) (j : Fin a.n) (k : Option (Fin a.n)) :
    Prime.Prepare.Bird.magnitude a.n (BirdDet.get a.n (flat (matrix a j k))) (Prime.Prepare.Bird.unit a) := by
  intro i hi c hc
  let x : Fin a.n := ⟨i,hi⟩
  let y : Fin a.n := ⟨c,hc⟩
  rw [array_read (flat_size _) x y,flat_matrix]
  have ordinary := Prime.Prepare.Bird.matrix_bound a i hi c hc
  rw [array_read (Prime.Prepare.Bird.table_size a) x y,Prime.Prepare.Bird.table_eq] at ordinary
  cases k with
  | none => exact ordinary
  | some k =>
    change ((integers a.B).updateCol j (Pi.single k 1) x y).natAbs ≤ _
    by_cases eq : y=j
    · rw [eq,Matrix.updateCol_self,Pi.single_apply]
      split <;> simp [Prime.Prepare.Bird.unit] <;> exact Nat.one_le_pow _ _ (by decide)
    · rw [Matrix.updateCol_ne eq]; exact ordinary

private theorem entries_flat {n : ℕ} (B : RationalBasis n) :
    entries B = List.ofFn (fun k : Fin (n*n) => B k.divNat k.modNat) := by
  rw [List.ofFn_mul']
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change B i j = B (Fin.mkDivMod i j).divNat (Fin.mkDivMod i j).modNat
  rw [Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]

def entryAt (a : Input) (t : ℕ) : ℚ := (entries a.B)[t]?.getD 0

theorem entry_at (a : Input) (i j : Fin a.n) : entryAt a (i.val*a.n+j.val)=a.B i j := by
  have ix := Prime.Prepare.Bird.offset_lt i.isLt j.isLt
  rw [entryAt,entries_flat,List.getElem?_eq_getElem (by simpa using ix),Option.getD_some,List.getElem_ofFn]
  have index : (⟨i.val*a.n+j.val,ix⟩ : Fin (a.n*a.n)) = Fin.mkDivMod i j := by ext; simp [Fin.mkDivMod,Nat.mul_comm]
  rw [index,Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]

def modelWords (a : Input) (j : Fin a.n) (k : Option (Fin a.n)) {w : Window} (wide : stdWidth a ≤ w.width) :
    Words w a.n (denominator a.B) (selector k) j.val where
  q := entryAt a
  atCell t := (flat (matrix a j k)).getD t 0
  entry i ri c ci := by
    let x : Fin a.n := ⟨i,ri⟩
    let y : Fin a.n := ⟨c,ci⟩
    rw [entry_at a x y]
    have eqn := array_read (flat_size (matrix a j k)) x y
    rw [BirdDet.get_eq,flat_matrix] at eqn
    change (flat (matrix a j k)).getD (i*a.n+c) 0 = _
    rw [Nat.mul_comm i a.n,show c=y.val from rfl,show i=x.val from rfl,eqn]
    cases k with
    | none => simp [matrix,value,selector]; rfl
    | some k =>
      by_cases eq : y=j
      · subst j
        by_cases row : x=k
        · subst k
          simp [matrix,value,selector,Matrix.updateCol_self,Pi.single_apply]
        · have ne : x.val≠k.val := fun h => row (Fin.ext h)
          simp [matrix,value,selector,Matrix.updateCol_self,Pi.single_apply,row,Ne.symm row,ne]
      · rw [matrix,Matrix.updateCol_ne eq]
        simp [value,selector,show y.val ≠ j.val from fun h => eq (Fin.ext h)]
        rfl
  pivotFit := j.isLt
  selFit := by cases k with | none => exact Nat.zero_le _ | some k => exact k.isLt
  width := (integer_widths wide).1
  words t ht := by
    have h : t < (entries a.B).length := by simpa only [entries_length] using ht
    simp only [entryAt,List.getElem?_eq_getElem h,Option.getD_some]
    exact (integer_widths wide).2 _ (List.getElem_mem h)

theorem raw_at (a : Input) {m : Memory} {p : ℕ} (raw : Packet.Stored m p (pairs (entries a.B))) (t : ℕ) (ht : t<a.n*a.n) :
    m (p+2*t)=(entryAt a t).num ∧ m (p+2*t+1)=((entryAt a t).den : ℤ) := by
  have raw_cons (ls : List ℚ) (i p : ℕ) (h : i < ls.length) (st : Packet.Stored m p (pairs ls)) :
      m (p+2*i) = (ls[i]).num ∧ m (p+2*i+1) = ((ls[i]).den : ℤ) := by
    induction ls generalizing i p with
    | nil => simp at h
    | cons q qs ih =>
      cases i with
      | zero =>
        have hd := Packet.left (xs := wordsQ q) (ys := pairs qs) st
        exact ⟨by simpa using Packet.head hd,by simpa [wordsQ] using hd 1 (by simp [wordsQ])⟩
      | succ i =>
        have next : Packet.Stored m (p+2) (pairs qs) := Packet.right (xs := wordsQ q) st
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih i (p+2) (by simpa using h) next
  have bound : t < (entries a.B).length := by simpa only [entries_length] using ht
  simpa only [entryAt,List.getElem?_eq_getElem bound,Option.getD_some] using raw_cons _ t p bound raw

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
