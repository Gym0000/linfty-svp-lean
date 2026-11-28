import LinftySVP.Layered.Impl.Parameters.EndpointCode
import LinftySVP.Layered.Impl.Parameters.ScaleBounds

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Model Preprocess.Radius
open scoped BigOperators

def row (a : Input) (i : Fin a.n) := List.ofFn fun j => [rationalInverse a.B i j]
def col (a : Input) (j : Fin a.n) := List.ofFn fun i => a.B i j
def entryWidth (a : Input) := 52*a.S^4+a.S+1
def lineWidth (a : Input) := a.n*(entryWidth a+1)+1

theorem entry_le (a : Input) : entryWidth a ≤ lineWidth a := by
  have := Nat.le_mul_of_pos_left (entryWidth a+1) a.valid.1
  unfold lineWidth; omega

private theorem zero_value : Fraction.zero.value = 0 := by simp [Fraction.zero,Fraction.value]

theorem column_eq (a : Input) (j : Fin a.n) :
    (column (col a j)).value = (rationalNorm (fun i => a.B i j) : ℚ) :=
  column_value _

theorem col_pos (a : Input) (j : Fin a.n) : 0 < (column (col a j)).value := by
  have pos := scaleUpper_pos a.B a.valid.1 a.valid.2
  have bound := Finset.inf'_le (f := fun j => rationalNorm (fun i => a.B i j)) (Finset.mem_univ j)
  rw [column_eq]
  exact_mod_cast pos.trans_le bound

def reciprocal (p : Fraction) (pos : 0 < p.value) : Fraction :=
  ⟨p.den,p.num.toNat,by
    have nz : 0 < p.num := by
      have dn : (0 : ℚ) < p.den := by exact_mod_cast p.positive
      have h := (div_pos_iff_of_pos_right dn).mp pos
      exact_mod_cast h
    omega⟩

theorem reciprocal_num_pos (p : Fraction) (pos : 0 < p.value) : 0 < p.num := by
  exact_mod_cast (div_pos_iff_of_pos_right (by exact_mod_cast p.positive)).mp pos

theorem reciprocal_value (p : Fraction) (pos : 0 < p.value) : (reciprocal p pos).value = p.value⁻¹ := by
  have n := reciprocal_num_pos p pos
  change (p.den : ℚ)/(p.num.toNat : ℚ) = ((p.num : ℚ)/p.den)⁻¹
  rw [inv_div]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg n.le

theorem reciprocal_width {p : Fraction} {B : ℕ} (pos : 0 < p.value) (h : p.width B) :
    (reciprocal p pos).width B := by
  refine ⟨h.2,?_⟩
  change bits ((p.num.toNat : ℕ) : ℤ) ≤ B
  rw [Int.toNat_of_nonneg (reciprocal_num_pos p pos).le]
  exact h.1

def sampleValue (a : Input) (inverse : Bool) (i : Fin a.n) : Fraction :=
  if inverse then (row a i).foldl sumColumn Fraction.zero
  else reciprocal (column (col a i)) (col_pos a i)

private theorem singleton_value (q : ℚ) : (column [q]).value = |q| := by
  change (Fraction.zero.take (Fraction.absOf q)).value = _
  rw [Fraction.take_value,Fraction.abs_value,zero_value,max_eq_right (abs_nonneg _)]

theorem row_value (a : Input) (i : Fin a.n) :
    (sampleValue a true i).value = ∑ j, |rationalInverse a.B i j| := by
  have fold (xs : List ℚ) (p : Fraction) :
      ((xs.map (fun q => [q])).foldl sumColumn p).value = p.value + (xs.map abs).sum := by
    induction xs generalizing p with
    | nil => simp
    | cons q qs ih => simp [ih,sumColumn,Fraction.plus_value,singleton_value,add_assoc]
  have g := fold (List.ofFn (rationalInverse a.B i)) Fraction.zero
  simpa [row,sampleValue,List.map_ofFn,Function.comp_def,List.sum_ofFn,zero_value] using g

theorem col_value (a : Input) (j : Fin a.n) :
    (sampleValue a false j).value = (rationalNorm (fun i => a.B i j) : ℚ)⁻¹ := by
  simp only [sampleValue,Bool.false_eq_true,ite_false,reciprocal_value,column_eq]

theorem inputWords (a : Input) (i j : Fin a.n) (q : ℤ) (mem : q ∈ wordsQ (a.B i j)) :
    bits q ≤ entryWidth a := by
  have enc := Preprocessing.matrix_entry_encoding_length_le a.B i j
  have e := Grid.encodedWidth (a.B i j)
  have lim : a.S ≤ entryWidth a := by unfold entryWidth; omega
  simp only [wordsQ,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl
  · exact e.num.trans (enc.trans lim)
  · exact e.den.trans (enc.trans lim)

theorem inverseWords (a : Input) (i j : Fin a.n) (q : ℤ) (mem : q ∈ wordsQ (rationalInverse a.B i j)) :
    bits q ≤ entryWidth a := by
  have enc := Preprocessing.matrix_entry_encoding_length_le (rationalInverse a.B) i j
  have e := Grid.encodedWidth (rationalInverse a.B i j)
  have b := inverse_size_polynomial a.B a.valid.1
  have top : 52*a.S^4 ≤ entryWidth a := by unfold entryWidth; omega
  have bound := enc.trans (b.trans top)
  simp only [wordsQ,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl
  · exact e.num.trans bound
  · exact e.den.trans bound

theorem width_fit (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) :
    2*lineWidth a+1 ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have s4 : 52*a.S^4 ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
  have ep : entryWidth a+1 ≤ 2*X := by unfold entryWidth; dsimp [X]; omega
  have dn : a.n ≤ X := by dsimp [X]; omega
  have upper := Nat.mul_le_mul dn ep
  rw [show X*(2*X) = 2*X^2 by ring] at upper
  have x1 : 1 ≤ X := by dsimp [X]; omega
  have le := Nat.pow_le_pow_right x1 (by decide : 2 ≤ 6)
  have pos := Nat.one_le_pow 6 X x1
  have wf : 100*X^6 ≤ (w.env 0).width := fit.trans (by simp [Window.env]; omega)
  unfold lineWidth; omega

def selected (a : Input) (inverse : Bool) : Fraction :=
  (List.ofFn (sampleValue a inverse)).foldl Fraction.take Fraction.zero

private theorem maximum_iff (ls : List Fraction) (p : Fraction) (x : ℚ) :
    (ls.foldl Fraction.take p).value ≤ x ↔ p.value ≤ x ∧ ∀ q ∈ ls, q.value ≤ x := by
  induction ls generalizing p with
  | nil => simp
  | cons q qs ih => simp only [List.foldl_cons,ih,Fraction.take_value,max_le_iff,List.forall_mem_cons]; tauto

private theorem selected_le (a : Input) (b : Bool) (x : ℚ) :
    (selected a b).value ≤ x ↔ 0 ≤ x ∧ ∀ i, (sampleValue a b i).value ≤ x := by
  simp only [selected,maximum_iff,zero_value,List.forall_mem_ofFn_iff]

theorem selected_rows (a : Input) : (selected a true).value = (inverseRowBound a.B : ℚ) := by
  let v (i : Fin a.n) : ℚ≥0 := ∑ j, (⟨|rationalInverse a.B i j|,abs_nonneg _⟩ : ℚ≥0)
  have val (i) : (v i : ℚ) = (sampleValue a true i).value := by
    rw [row_value]; exact map_sum NNRat.coeHom _ _
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0,a.valid.1⟩,Finset.mem_univ _⟩ v
  apply le_antisymm
  · apply (selected_le ..).2
    refine ⟨NNRat.coe_nonneg _,fun j => ?_⟩
    rw [← val]
    exact_mod_cast (Finset.le_sup (f := v) (Finset.mem_univ j))
  · change ((Finset.univ.sup v : ℚ≥0) : ℚ) ≤ _
    rw [eq,val]
    exact ((selected_le ..).1 le_rfl).2 i

theorem selected_columns (a : Input) :
    (selected a false).value = (scaleUpper a.B a.valid.1 : ℚ)⁻¹ := by
  let v (j : Fin a.n) := rationalNorm (fun i => a.B i j)
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf' ⟨⟨0,a.valid.1⟩,Finset.mem_univ _⟩ v
  have pos : (0 : ℚ) < scaleUpper a.B a.valid.1 := by exact_mod_cast scaleUpper_pos a.B a.valid.1 a.valid.2
  apply le_antisymm
  · refine (selected_le ..).2 ⟨(inv_pos.mpr pos).le,fun j => ?_⟩
    rw [col_value]
    exact inv_anti₀ pos (by exact_mod_cast Finset.inf'_le (f := v) (Finset.mem_univ j))
  · rw [show scaleUpper a.B a.valid.1 = v i from eq,← col_value a i]
    exact ((selected_le ..).1 le_rfl).2 i

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
