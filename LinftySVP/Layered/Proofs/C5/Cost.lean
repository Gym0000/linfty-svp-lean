import LinftySVP.Layered.Proofs.Banaszczyk.Transference
import LinftySVP.Preprocessing.LLLGeometry
import LinftySVP.Layered.Proofs.C5.Geometry
import LinftySVP.Layered.Proofs.Gamma

/-! Charges are on the run whose value is selected. Query operands, returned
coefficients and nested work are retained at call boundaries. All constants
in the estimates precede the dimension, ambient size and input bit length. -/

namespace LinftySVP.Layered.Main.C5
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open scoped BigOperators

/-- MV13 Lemmas 4.6, 5.3. Every parity class at each prefix has a representative
within H last-GS heights. All comparisons here are squared rational comparisons. -/
def LayerCap {m d} (B : Mat m d) (H : ℕ) : Prop := ∀ j : Fin d,
  let P := block B 0 (j.val+1)
  ∀ z : Coeff (j.val+1), ∃ w, parity w = parity z ∧
    normSq (position P w) ≤ (H : ℚ)^2 * gsSq B j

def KernelBound (o : Oracle) (base : ℕ) : Prop := ∃ C e : ℕ, ∀ {m d} (B : Mat m d),
  0 < d → FullColRank B → (o B).work ≤ C * base^d * (width B)^e

/-- Child facts refer to the actual matrix stored in that invocation. -/
structure Profile {α} (r : Run α) (o : Oracle) (limit P : ℕ) : Prop where
  admin : r.localOps + r.calls.length ≤ P
  children : ∀ q ∈ r.calls, 0 < q.rank ∧ q.rank ≤ limit ∧ FullColRank q.basis ∧
    q.input ≤ P ∧ q.ops = (o q.basis).work ∧ q.answer = (o q.basis).out

open FasterSVP.GDD26.A4Math
open private gs_real from LinftySVP.Layered.Proofs.C5.Voronoi
open private ArithmeticProof.initial_basis ArithmeticProof.reduceChange ArithmeticProof.reduceChange_basis
  ArithmeticProof.swap_unit ArithmeticProof.swap_col ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic
open private change_combine combine_unit from LinftySVP.Layered.Proofs.C5.Slide

private def productSize {α : Type} [CommSemiring α] (s a b : α) := 2*(2*s+1)+s*s*(2*s+6*(a+b)+11)
private def inverseSize {α : Type} [CommSemiring α] (s a : α) := 2*(2*s+1)+s*s*(4*(s*s+s*a)+8*(s*(a+1)+1)+6)
private def coordinateSize {α : Type} [CommSemiring α] (s : α) := productSize s (inverseSize s (productSize s s s)) s
private def basisSize {α : Type} [CommSemiring α] (s b : α) := 2*(2*s+1)+s*s*(2*b+4*(s+1)+3)
private def changesSize {α : Type} [CommSemiring α] (s b : α) :=
  (2*s+1+basisSize s b) + (2*s+1+productSize s (coordinateSize s) (basisSize s b))

private theorem product_size_bound {m d n s a b : ℕ} (A : Mat m d) (B : Mat d n)
    (hm : m ≤ s) (hd : d ≤ s) (hn : n ≤ s) (ha : size A ≤ a) (hb : size B ≤ b) :
    size (A*B) ≤ productSize s a b := by
  apply (size_mul_le A B).trans
  have x := Encoding.encNat_length_le_value m
  have y := Encoding.encNat_length_le_value n
  dsimp [productSize]
  have eq : 2*(2*s+1) = (2*s+1)+(2*s+1) := by omega
  rw [eq]
  gcongr <;> omega

private theorem inverse_size_bound {d s a} (A : Mat d d) (hd : d ≤ s) (ha : size A ≤ a) :
    size A⁻¹ ≤ inverseSize s a := by
  apply (size_inv_le A).trans
  dsimp [inverseSize]
  have := Encoding.encNat_length_le_value d
  gcongr; omega

private noncomputable def leftCoordinates {m d} (B : Mat m d) := (B.transpose*B)⁻¹*B.transpose

private theorem coordinates_left {m d} (B : Mat m d) (h : FullColRank B) :
    leftCoordinates B * B = 1 := by
  rw [leftCoordinates,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (A4.gram_isUnit B h)]

private theorem coordinates_size {m d s} (B : Mat m d) (hb : width B ≤ s) :
    size (leftCoordinates B) ≤ coordinateSize s := by
  have hm : m ≤ s := by dsimp [width] at hb; omega
  have hd : d ≤ s := by dsimp [width] at hb; omega
  have sz : size B ≤ s := by dsimp [width] at hb; omega
  have tr : size B.transpose ≤ s := (size_transpose B).le.trans sz
  exact product_size_bound _ _ hd hd hm
    (inverse_size_bound _ hd (product_size_bound _ _ hd hm hd tr sz)) tr

private def ColumnBound {m d} (A : Mat m d) (b : ℕ) : Prop :=
  ∀ j, FasterSVP.GDD26.norm (col A j) ≤ (2:ℝ)^b

private theorem col_entry_abs {m d} (A : Mat m d) (i : Fin m) (j : Fin d) :
    |(A i j : ℝ)| ≤ FasterSVP.GDD26.norm (col A j) := by
  have h := PiLp.norm_apply_le (toE (col A j)) i
  rw [norm_toE] at h
  exact h

private theorem input_columns {m d} (A : Mat m d) (s : ℕ) (hs : width A ≤ s) :
    ColumnBound A (2*s) := by
  intro j
  have sz : size A ≤ s := by dsimp [width] at hs; omega
  have ms : m ≤ s := by dsimp [width] at hs; omega
  have e : ((normSq (col A j) : ℚ) : ℝ) ≤ (m:ℝ)*((2:ℝ)^s)^2 := by
    simp only [normSq,col,Rat.cast_sum,Rat.cast_pow]
    calc
      _ ≤ ∑ _i : Fin m, ((2:ℝ)^s)^2 := Finset.sum_le_sum fun i _ =>
        (sq_abs ((A i j : ℚ):ℝ)) ▸ pow_le_pow_left₀ (abs_nonneg _)
          ((abs_entry_lt_two_pow_size A i j).le.trans (pow_le_pow_right₀ (by norm_num) sz)) 2
      _ = _ := by simp
  have mp : (m:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast ms.trans (Nat.lt_two_pow_self : s < 2^s).le
  have p : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  unfold FasterSVP.GDD26.norm
  rw [Real.sqrt_le_left (by positivity)]
  rw [two_mul,pow_add]
  nlinarith [mul_le_mul_of_nonneg_right mp (sq_nonneg ((2:ℝ)^s)),
    mul_nonneg (show 0 ≤ (2:ℝ)^s-1 by linarith) (pow_nonneg (show (0:ℝ) ≤ 2^s by positivity) 3)]

private theorem gs_le_column {m d} (A : Mat m d) (h : FullColRank A) (j : Fin d) :
    ‖gs A j‖ ≤ FasterSVP.GDD26.norm (col A j) := by
  have hr := prefixMatrix_fullColRank A h j
  rw [gs_norm_eq_projected_prefix A j hr]
  exact A4.norm_orthogonalProjection_le _ hr _

private theorem reduced_columns {m d} (A : Mat m d) (h : SizeReduced A) (b : ℕ)
    (gr : ∀ j, ‖gs A j‖ ≤ (2:ℝ)^b) : ColumnBound A (b+d+1) := by
  intro j
  have sq := sizeReduced_length_bound A h j
  have each (i : Fin d) := pow_le_pow_left₀ (norm_nonneg _) (gr i) 2
  have sum := Finset.sum_le_sum (s := Finset.univ.filter (· < j)) (fun i _ => each i)
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have card : ((Finset.univ.filter (· < j)).card:ℝ) ≤ d := by
    exact_mod_cast (show (Finset.univ.filter (· < j)).card ≤ d from
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
  have dim : (d:ℝ)+1 ≤ (2:ℝ)^d := by exact_mod_cast Nat.lt_two_pow_self
  rw [norm_toE] at sq
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [pow_add,pow_add,pow_one]
  have sqd : (d:ℝ)+1 ≤ ((2:ℝ)^d)^2 := dim.trans
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  change FasterSVP.GDD26.norm (col A j)^2 ≤ _
  nlinarith [each j,mul_le_mul_of_nonneg_right card (sq_nonneg ((2:ℝ)^b)),
    mul_le_mul_of_nonneg_right sqd (sq_nonneg ((2:ℝ)^b))]

private theorem changed_widths {m d s b} (B : Mat m d) (h : FullColRank B) (U : Change d)
    (hs : width B ≤ s) (mag : ColumnBound (applyChange B U) b) :
    width (applyChange B U) + width (intMatrixRat U) ≤ changesSize s b := by
  let A := applyChange B U
  have hm : m ≤ s := by dsimp [width] at hs; omega
  have hd : d ≤ s := by dsimp [width] at hs; omega
  have sz : size B ≤ s := by dsimp [width] at hs; omega
  have inLat (j : Fin d) : col A j ∈ FasterSVP.GDD26.lattice B :=
    lattice_mul_intMatrix_subset B U (col_mem_lattice A j)
  have small : size A ≤ basisSize s b := by
    have bound := size_le_of_entry_bound A (denLcm B) b (denLcm_pos B)
      (fun i j => entry_den_dvd_of_mem_lattice B (inLat j) i)
      (fun i j => (col_entry_abs A i j).trans (mag j))
    have den := Encoding.denLcm_size_le B
    have dims : (encNat m).length + (encNat d).length ≤ 2*(2*s+1) := by
      have := Encoding.encNat_length_le_value m
      have := Encoding.encNat_length_le_value d
      omega
    exact bound.trans (Nat.add_le_add dims (by gcongr; omega))
  have restore : intMatrixRat U = leftCoordinates B * A := by
    change _ = leftCoordinates B * (B*intMatrixRat U)
    rw [← Matrix.mul_assoc,coordinates_left B h,Matrix.one_mul]
  have product := product_size_bound (leftCoordinates B) A hd hm hd (coordinates_size B hs) small
  rw [← restore] at product
  change m+d+size A+1+(d+d+size (intMatrixRat U)+1) ≤ _
  dsimp [changesSize]
  omega

private theorem denominator_le_bits {m d} (B : Mat m d) : denominator B ≤ 2^size B := by
  have bound : denominator B ≤ 2^(∑ i, ∑ j, (B i j).den.size) := by
    unfold denominator
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    intro i _
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j _ => (Nat.lt_size_self _).le
  apply bound.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [Encoding.size_eq_sum]
  have each (i : Fin m) (j : Fin d) : (B i j).den.size ≤ (encRat (B i j)).length := by
    rw [Encoding.encRat_length]; omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j))
  omega

private theorem initial_volume_bounds {m d} (B : Mat m d) (h : FullColRank B) :
    let s := width B
    (∀ q, prefixVolume (denominator B) B q ≤ (2:ℚ)^(6*s*d)) ∧
    lllPotential (denominator B) B ≤ (2:ℚ)^(6*s*d*d) := by
  let s := width B
  have sz : size B ≤ s := by dsimp [s,width]; omega
  have den : (denominator B : ℚ) ≤ (2:ℚ)^s := by
    exact_mod_cast (denominator_le_bits B).trans (Nat.pow_le_pow_right (by decide) sz)
  have mag := input_columns B s le_rfl
  have term (i : Fin d) : (denominator B : ℚ)^2*gsSq B i ≤ (2:ℚ)^(6*s) := by
    have gr := pow_le_pow_left₀ (norm_nonneg _) ((gs_le_column B h i).trans (mag i)) 2
    rw [← gs_real] at gr
    have qr : gsSq B i ≤ ((2:ℚ)^(2*s))^2 := by exact_mod_cast gr
    have p := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg' _) den 2) qr
      (show 0 ≤ gsSq B i by unfold gsSq normSq; positivity) (sq_nonneg _)
    apply p.trans_eq
    rw [← pow_mul (2:ℚ) s 2,← pow_mul (2:ℚ) (2*s) 2,← pow_add,show s*2+(2*s)*2=6*s by ring]
  have pref (q : ℕ) : prefixVolume (denominator B) B q ≤ (2:ℚ)^(6*s*d) := by
    rw [pow_mul]
    unfold prefixVolume
    calc
      _ ≤ ∏ _i : Fin d, (2:ℚ)^(6*s) := by
        apply Finset.prod_le_prod₀
        · intro i _; split <;> first | positivity | unfold gsSq normSq; positivity
        · intro i _; split
          · exact term i
          · exact one_le_pow₀ (by norm_num)
      _ = _ := by simp
  refine ⟨pref,?_⟩
  rw [pow_mul]
  apply le_trans (b := ∏ _i : Fin d, (2:ℚ)^(6*s*d))
  · exact Finset.prod_le_prod₀ (fun i _ => by
      unfold prefixVolume
      apply Finset.prod_nonneg
      intro j _
      split <;> first | positivity | unfold gsSq normSq; positivity) (fun _ _ => pref _)
  · simp [s]

private def lllFuelBound {α : Type} [CommSemiring α] (s : α) := 4*(6*s*s*s+2)

private theorem lll_fuel_bound {m d} (B : Mat m d) (h : FullColRank B) :
    4*((lllPotential (denominator B) B).num.natAbs.size+1) ≤ lllFuelBound (width B) := by
  obtain ⟨v,_,eq⟩ := lll_potential_integral B h 1 (by simp)
  rw [ArithmeticProof.initial_basis] at eq
  have bound := (initial_volume_bounds B h).2
  rw [eq] at bound ⊢
  simp only [Rat.num_natCast,Int.natAbs_natCast]
  have b : v ≤ 2^(6*width B*d*d) := by exact_mod_cast bound
  have hd : d ≤ width B := by unfold width; omega
  have sq : 6*width B*d*d ≤ 6*width B*width B*width B := by gcongr
  have sz : v.size ≤ 6*width B*d*d+1 := Nat.size_le.mpr
    (b.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  dsimp [lllFuelBound]; omega

private theorem columnBound_mono {m d a b} {B : Mat m d} (h : ColumnBound B a) (le : a ≤ b) :
    ColumnBound B b := fun j => (h j).trans (pow_le_pow_right₀ (by norm_num) le)

private theorem fee_mono {a b : ℕ} (ab : a ≤ b) : arithmeticFee a ≤ arithmeticFee b := by
  unfold arithmeticFee; gcongr

private def lllArgument {α : Type} [CommSemiring α] (s b : α) := s + 3*changesSize s b

private theorem lll_one_charge {m d} (B : Mat m d) (f : ℕ) (U : Change d) :
    let V := ArithmeticProof.reduceChange B U
    let C := applyChange B V
    let w := width B+width (applyChange B U)+width C+width (intMatrixRat V)
    let r : Run (Change d) := match badPair C with
      | none => pure V
      | some (i,j) => lllLoop B f (combine V (swapCols i j))
    lllLoop B (f+1) U = ⟨r.out,arithmeticFee w+r.localOps,r.calls,max w r.peak⟩ := by
  simp only [lllLoop,ArithmeticProof.matRead,Bind.bind,arithmetic,List.nil_append]
  rfl

private theorem lll_loop_budget {m d} (B : Mat m d) (h : FullColRank B) (s b : ℕ)
    (hs : width B ≤ s) (f a : ℕ) (U : Change d) (hu : IsUnit U.det)
    (mag : ColumnBound (applyChange B U) a) (room : a+f*(d+1) ≤ b) :
    let r := lllLoop B f U
    r.calls = [] ∧ r.localOps ≤ f*arithmeticFee (lllArgument s b)+1 ∧ r.peak ≤ lllArgument s b ∧
      width (applyChange B r.out)+width (intMatrixRat r.out) ≤ changesSize s b := by
  have current := changed_widths B h U hs (columnBound_mono mag (show a ≤ b by omega))
  induction f generalizing a U with
  | zero => exact ⟨rfl,by simp [lllLoop,paid],Nat.zero_le _,current⟩
  | succ f ih =>
    let V := ArithmeticProof.reduceChange B U
    let A := applyChange B U
    let C := applyChange B V
    have hv : IsUnit V.det := combine_unit hu (sizeReductionChange_isUnit A 0)
    have sz : SizeReduced C := by
      rw [show C = reduceSuffix A 0 from ArithmeticProof.reduceChange_basis B U]
      exact reduceSuffix_sizeReduced _ 0 (by intros; omega)
    have nextmag : ColumnBound C (a+(d+1)) := by
      rw [← Nat.add_assoc]
      apply reduced_columns C sz
      intro j
      change ‖gs (applyChange B (ArithmeticProof.reduceChange B U)) j‖ ≤ _
      rw [ArithmeticProof.reduceChange_basis,reduceSuffix_gs]
      exact (gs_le_column A (fullColRank_mul_intMatrix B h U hu) j).trans (mag j)
    have room' : a+(d+1)+f*(d+1) ≤ b := by rw [Nat.succ_mul] at room; omega
    have next := changed_widths B h V hs (columnBound_mono nextmag (show a+(d+1) ≤ b by omega))
    let w := width B + width A + width C + width (intMatrixRat V)
    have wb : w ≤ lllArgument s b := by
      dsimp only [w,C,A,lllArgument]; omega
    have fee := fee_mono wb
    rw [lll_one_charge]
    dsimp only
    cases hit : badPair C with
    | none =>
      change [] = ([] : List Query) ∧ arithmeticFee w+0 ≤ _ ∧ max w 0 ≤ _ ∧ _
      refine ⟨rfl,?_,by simpa using wb,next⟩
      rw [Nat.succ_mul]; omega
    | some pair =>
      obtain ⟨i,j⟩ := pair
      let W := combine V (swapCols i j)
      have hw : IsUnit W.det := combine_unit hv (ArithmeticProof.swap_unit i j)
      have wm : ColumnBound (applyChange B W) (a+(d+1)) := by
        intro t
        rw [show W=combine V (swapCols i j) from rfl,change_combine,ArithmeticProof.swap_col C i j t]
        exact nextmag _
      obtain ⟨calls,ops,peak,out⟩ := ih (a+(d+1)) W hw wm room' (changed_widths B h W hs
        (columnBound_mono wm (show a+(d+1) ≤ b by omega)))
      refine ⟨calls,?_,max_le wb peak,out⟩
      change arithmeticFee w+(lllLoop B f W).localOps ≤ _
      rw [Nat.succ_mul]; omega

private abbrev PositiveSize := {s : ℕ // 1 ≤ s}
private abbrev sizeArgument (x : PositiveSize) := x.val

private theorem polynomial_growth (p : Polynomial ℕ) :
    Poly sizeArgument (fun x => p.eval (sizeArgument x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add (fun x => x.2) hq
  | monomial n a => exact ⟨a,n,fun x => Polynomial.eval_monomial.le⟩

private def feePolynomial {α : Type} [CommSemiring α] (s : α) := 64*(s+2)^8

private def lllTotal {α : Type} [CommSemiring α] (s : α) :=
  let f := lllFuelBound s
  let b := 2*s+f*(s+1)
  let arg := lllArgument s b
  feePolynomial (s+f)+f*feePolynomial arg+1+(s+f+arg)+changesSize s b

private theorem lll_total_poly : Poly sizeArgument (fun x => lllTotal (sizeArgument x)) := by
  have p := polynomial_growth (lllTotal (Polynomial.X : Polynomial ℕ))
  simpa only [lllTotal,lllFuelBound,lllArgument,changesSize,coordinateSize,basisSize,inverseSize,
    productSize,feePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X] using p

/-- LLL82 Prop. 1.26 and §1, polynomial input/output and bit charges of this LLL loop. -/
theorem lll_bits_work : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), FullColRank B →
    (lll B).work + (lll B).peak + width (intMatrixRat (lll B).out) +
      width (applyChange B (lll B).out) ≤ C * (width B)^e := by
  obtain ⟨C,k,poly⟩ := lll_total_poly
  refine ⟨C,k,?_⟩
  intro m d B h
  let s := width B
  let p := (lllPotential (denominator B) B).num.natAbs.size
  let n := lllFuelBound s
  let b := 2*s+n*(s+1)
  let arg := lllArgument s b
  let f := 4*(p+1)
  have sp : 1 ≤ s := by dsimp [s,width]; omega
  have fn : f ≤ n := lll_fuel_bound B h
  have pn : p ≤ n := by dsimp [f] at fn; omega
  have dim : d ≤ s := by dsimp [s,width]; omega
  have room : 2*s+f*(d+1) ≤ b := Nat.add_le_add_left (Nat.mul_le_mul fn (by omega)) _
  have start : ColumnBound (applyChange B 1) (2*s) := by
    rw [ArithmeticProof.initial_basis]; exact input_columns B s le_rfl
  obtain ⟨calls,ops,peak,out⟩ := lll_loop_budget B h s b le_rfl f _ 1 (by simp) start room
  let r := lllLoop B f 1
  change r.calls = [] at calls
  change r.localOps ≤ f*arithmeticFee arg+1 at ops
  change r.peak ≤ arg at peak
  change width (applyChange B r.out)+width (intMatrixRat r.out) ≤ changesSize s b at out
  have cost := Nat.mul_le_mul_right (arithmeticFee arg) fn
  have fee := fee_mono (Nat.add_le_add_left pn s)
  apply le_trans _ (poly ⟨s,sp⟩)
  change arithmeticFee (s+p)+r.localOps+(([]++r.calls).map Query.ops).sum+max (s+p) r.peak+
    width (intMatrixRat r.out)+width (applyChange B r.out) ≤
    arithmeticFee (s+n)+n*arithmeticFee arg+1+(s+n+arg)+changesSize s b
  rw [calls]
  simp only [List.append_nil,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

open private ArithmeticProof.gcdInit ArithmeticProof.gcdStep ArithmeticProof.mixCols
  from LinftySVP.Layered.Proofs.C5.Arithmetic

/-- The weighted sum of successive absolute Bézout coefficients does not increase
under one Euclidean division. It bounds the next coefficient since the divisor is positive. -/
private theorem euclidean_weight (r u : ℕ) (a b : ℤ) :
    r*(b-(u/r:ℕ)*a).natAbs + u%r*a.natAbs ≤ u*a.natAbs + r*b.natAbs := by
  have sub := Int.natAbs_sub_le b ((u/r : ℕ)*a)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at sub
  calc
    _ ≤ r*(b.natAbs+(u/r)*a.natAbs) + u%r*a.natAbs := by gcongr
    _ = (u%r+r*(u/r))*a.natAbs+r*b.natAbs := by ring
    _ = _ := by rw [Nat.mod_add_div]

private theorem xgcd_bounded (r u : ℕ) (s t a b : ℤ) (M : ℕ)
    (h₁ : u*s.natAbs+r*a.natAbs ≤ M) (h₂ : u*t.natAbs+r*b.natAbs ≤ M)
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hs : s.natAbs ≤ M) (ht : t.natAbs ≤ M) :
    (Nat.xgcdAux r s t u a b).2.1.natAbs ≤ M ∧ (Nat.xgcdAux r s t u a b).2.2.natAbs ≤ M := by
  induction r using Nat.strong_induction_on generalizing u s t a b with
  | h r ih =>
    by_cases zero : r=0
    · subst r
      simpa using And.intro ha hb
    have pos : 0 < r := Nat.pos_of_ne_zero zero
    rw [Nat.xgcdAux_rec pos]
    have next (s a : ℤ) (h : u*s.natAbs+r*a.natAbs ≤ M) :=
      (euclidean_weight r u s a).trans h
    have small (s a : ℤ) (h : u*s.natAbs+r*a.natAbs ≤ M) :
        (a-(u/r:ℕ)*s).natAbs ≤ M :=
      (Nat.le_mul_of_pos_left _ pos).trans ((Nat.le_add_right ..).trans (next s a h))
    exact ih _ (Nat.mod_lt u pos) _ _ _ _ _ (next s a h₁) (next t b h₂) hs ht (small s a h₁) (small t b h₂)

private theorem bezout_bounded (a b : ℤ) {M : ℕ} (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M)
    (one : 1 ≤ M) : (Int.gcdA a b).natAbs ≤ M ∧ (Int.gcdB a b).natAbs ≤ M := by
  have natBounds (x y : ℕ) (hx : x ≤ M) (hy : y ≤ M) :
      (Nat.gcdA x y).natAbs ≤ M ∧ (Nat.gcdB x y).natAbs ≤ M := by
    exact xgcd_bounded x y 1 0 0 1 M (by simpa) (by simpa) (by simp) (by simpa) (by simpa) (by simp)
  have res := natBounds a.natAbs b.natAbs ha hb
  cases a <;> cases b <;> simpa [Int.gcdA,Int.gcdB] using res

private theorem completion_entries {d} (z : Coeff d) (hd : 0 < d) {M : ℕ} (one : 1 ≤ M)
    (bound : ∀ i, (z i).natAbs ≤ M) (i l : Fin d) : (completion z i l).natAbs ≤ (2*M)^d := by
  let o : Fin d := ⟨0,hd⟩
  let step := ArithmeticProof.gcdStep z o
  let init : ℤ × Change d := ((z o).natAbs,ArithmeticProof.gcdInit z o)
  have growth (s : ℤ × Change d) (j : Fin d) {K : ℕ} (hg : s.1.natAbs ≤ M)
      (hs : ∀ i l, (s.2 i l).natAbs ≤ K) :
      (step s j).1.natAbs ≤ M ∧ ∀ i l, ((step s j).2 i l).natAbs ≤ K*(2*M) := by
    by_cases skip : j=o ∨ z j=0
    · simp only [step,ArithmeticProof.gcdStep,ite_eq_left skip]
      exact ⟨hg,fun i l => (hs i l).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
    let g : ℤ := Int.gcd s.1 (z j)
    obtain ⟨au,bv⟩ := bezout_bounded s.1 (z j) hg (bound j) one
    have bb := (Int.natAbs_ediv_le_natAbs (z j) g).trans (bound j)
    simp only [step,ArithmeticProof.gcdStep,ite_eq_right skip]
    refine ⟨(Nat.gcd_le_right _ (Int.natAbs_pos.mpr (fun e => skip (Or.inr e)))).trans (bound j),?_⟩
    intro i l
    have mix (w v a b : ℤ) (hw : w.natAbs ≤ K) (hv : v.natAbs ≤ K)
        (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) : (w*a+v*b).natAbs ≤ K*(2*M) := by
      have e := Int.natAbs_add_le (w*a) (v*b)
      rw [Int.natAbs_mul,Int.natAbs_mul] at e
      exact e.trans ((Nat.add_le_add (Nat.mul_le_mul hw ha) (Nat.mul_le_mul hv hb)).trans_eq (by ring))
    unfold ArithmeticProof.mixCols
    split
    · exact mix _ _ _ _ (hs i o) (hs i j) ((Int.natAbs_ediv_le_natAbs s.1 g).trans hg) bb
    split
    · exact mix _ _ _ _ (by simpa using hs i o) (hs i j) bv au
    · exact (hs i l).trans (Nat.le_mul_of_pos_right _ (by omega))
  have fold (L : List (Fin d)) (s : ℤ × Change d) (K : ℕ) (hg : s.1.natAbs ≤ M)
      (hs : ∀ i l, (s.2 i l).natAbs ≤ K) :
      ∀ i l, ((L.foldl step s).2 i l).natAbs ≤ K*(2*M)^L.length := by
    induction L generalizing s K with
    | nil => simpa using hs
    | cons j L ih =>
      obtain ⟨hg',hs'⟩ := growth s j hg hs
      simpa [pow_succ',Nat.mul_assoc] using ih (step s j) _ hg' hs'
  have initial (i l : Fin d) : (init.2 i l).natAbs ≤ 1 := by
    simp only [init,ArithmeticProof.gcdInit]
    split <;> split <;> decide
  have res := fold (List.finRange d) init 1 (show (Int.ofNat (z o).natAbs).natAbs ≤ M from bound o) initial i l
  have readback : completion z = ((List.finRange d).foldl step init).2 := by
    simp only [completion,dite_eq_left hd,matrixView_read]
    rfl
  simpa only [readback,List.length_finRange,one_mul] using res

/-- GDD26 App. A.4, signed iterative extended gcd. The bound concerns the
actual product of the two-column Bézout updates. -/
theorem completion_bits : ∃ C e : ℕ, ∀ {d} (z : Coeff d), z ≠ 0 →
    width (intMatrixRat (completion z)) ≤ C * (d + zwidth z)^e := by
  refine ⟨40,4,?_⟩
  intro d z nz
  have hd : 0 < d := by
    by_contra! h
    apply nz
    funext i
    exact False.elim (by have := i.isLt; omega)
  let s := d+zwidth z
  have ds : d ≤ s := Nat.le_add_right .. 
  have sp : 1 ≤ s := by omega
  have limb (j : Fin d) : (z j).natAbs ≤ 2^s := by
    have e := Finset.single_le_sum (s := Finset.univ) (f := fun i => (z i).natAbs.size+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    apply (Nat.size_le.mp _).le
    dsimp [s,zwidth]
    omega
  have mag (i j : Fin d) : (completion z i j).natAbs ≤ 2^((s+1)*d) := by
    simpa only [pow_mul,pow_succ',mul_comm 2 (2^s)] using
      completion_entries z hd (Nat.one_le_two_pow) limb i j
  have word (i j : Fin d) : (encRat (intMatrixRat (completion z) i j)).length ≤
      2*((s+1)*d+2)+3 := by
    have e : (completion z i j).natAbs.size ≤ (s+1)*d+1 := Nat.size_le.mpr
      ((mag i j).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    change (encRat ((completion z i j : ℤ) : ℚ)).length ≤ _
    simp only [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast]
    change 2 * ((completion z i j).natAbs.size+1)+3 ≤ _
    omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => word i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  have len := Encoding.encNat_length_le_value d
  unfold width
  rw [Encoding.size_eq_sum]
  change _ ≤ 40*s^4
  have p : 1 ≤ s^2 := Nat.one_le_pow _ _ sp
  have q : s ≤ s^2 := by nlinarith
  have le : d*(d*(2*((s+1)*d+2)+3)) ≤ s*(s*(2*((s+1)*s+2)+3)) := by gcongr
  nlinarith [total.trans le, Nat.mul_le_mul q p, Nat.mul_le_mul q q,
    Nat.mul_le_mul q (le_refl (s^2))]

open private parity_bound vec_pos from LinftySVP.Layered.Proofs.C5.Voronoi

/-- MV13 Thm. 3.2, at most one pair of facets per nonzero parity class. -/
theorem facet_count {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) : V.length ≤ 2*(2^d-1) := by
  classical
  let S := V.toFinset
  let T := (Finset.range (2^d)).erase 0
  have rel {u} (hu : u ∈ S) : Relevant B u := (hv.2 u).mp (List.mem_toFinset.mp hu)
  have maps : (S : Set (Coeff d)).MapsTo parity T := by
    intro u hu
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_range.mpr (parity_bound _)⟩
    intro p
    have nu := (rel hu).1
    have nz : (0 : Coeff d) ≠ -u := by simpa using nu
    have bad := (rel hu).2 0 (by simpa [parity] using p.symm) (Ne.symm nu) nz
    have pos : 0 < score B 0 u := by simpa only [score,zero_add] using vec_pos h nu
    have ez : score B 0 (0 : Coeff d) = 0 := by simp [score, position, normSq, Matrix.mulVec,dotProduct]
    linarith
  have fiber (b : ℕ) : (S.filter (fun z => parity z = b)).card ≤ 2 := by
    let F := S.filter (fun z => parity z = b)
    by_cases ne : F.Nonempty
    · obtain ⟨v,hv'⟩ := ne
      obtain ⟨vs,pv⟩ := Finset.mem_filter.mp hv'
      apply le_trans (Finset.card_le_card (t := {v,-v}) ?_) Finset.card_le_two
      intro u hu
      obtain ⟨us,pu⟩ := Finset.mem_filter.mp hu
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! hn
      have a := (rel vs).2 u (pu.trans pv.symm) hn.1 hn.2
      have b' := (rel us).2 v (pv.trans pu.symm) hn.1.symm (fun e => hn.2 (by simp [e]))
      exact (lt_asymm a b')
    · change F.card ≤ 2
      simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  calc
    V.length = S.card := (List.toFinset_card_of_nodup hv.1).symm
    _ = _ := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _b ∈ T, 2 := Finset.sum_le_sum fun b _ => fiber b
    _ = _ := by
      have hz : 0 ∈ Finset.range (2^d) := Finset.mem_range.mpr (pow_pos (by decide) d)
      simp [T,Finset.card_erase_of_mem hz,Nat.mul_comm]

open private face_spec facetRatio position_zero position_neg position_sub position_smul norm_sub_scale
  vec_pos view_value walk_output from LinftySVP.Layered.Proofs.C5.Voronoi

private def vectorWidth {α : Type} [CommSemiring α] (s b : α) := 1+s*(b+2)
private def coefficientExponent {α : Type} [CommSemiring α] (s b : α) := s+coordinateSize s+b
private def residualWidth {α : Type} [CommSemiring α] (s b : α) := 1+s*(2*b+4*(2*s+3)+3)
private def walkWords {α : Type} [CommSemiring α] (s : α) :=
  s+residualWidth s (2*s)+8*(s+1)+2*vectorWidth s (coefficientExponent s (3*s+1))+10

private theorem coord_le_norm {m} (x : Point m) (i : Fin m) : |(x i:ℝ)| ≤ FasterSVP.GDD26.norm x :=
  col_entry_abs (fun j (_ : Fin 1) => x j) i 0

private theorem adjoint_coefficients {m d s b} (B : Mat m d) (h : FullColRank B) (hs : width B ≤ s)
    (z : Coeff d) (mag : FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^b) (i : Fin d) :
    (z i).natAbs ≤ 2^coefficientExponent s b := by
  let L := leftCoordinates B
  let v := position B z
  have restored : L.mulVec v = fun j => (z j:ℚ) := by
    change (leftCoordinates B).mulVec (B.mulVec _) = _
    rw [Matrix.mulVec_mulVec,coordinates_left B h,Matrix.one_mulVec]
  have eq := congrFun restored i
  change (∑ j, L i j*v j) = (z i:ℚ) at eq
  have eqR : ∑ j, (L i j:ℝ)*(v j:ℝ) = (z i:ℝ) := by exact_mod_cast eq
  have sz := coordinates_size B hs
  have hd : m ≤ s := by unfold width at hs; omega
  have mp : (m:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast hd.trans (Nat.lt_two_pow_self : s < 2^s).le
  have each (j : Fin m) : |(L i j:ℝ)*(v j:ℝ)| ≤ (2:ℝ)^coordinateSize s * 2^b := by
    rw [abs_mul]
    apply mul_le_mul
    · exact (abs_entry_lt_two_pow_size L i j).le.trans (pow_le_pow_right₀ (by norm_num) sz)
    · exact (coord_le_norm v j).trans mag
    · exact abs_nonneg _
    · positivity
  have bound : |(z i:ℝ)| ≤ (2:ℝ)^coefficientExponent s b := by
    rw [← eqR]
    calc
      _ ≤ ∑ j, |(L i j:ℝ)*(v j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (2:ℝ)^coordinateSize s*2^b := Finset.sum_le_sum (fun j _ => each j)
      _ = (m:ℝ)*_ := by simp
      _ ≤ (2:ℝ)^s*(2^coordinateSize s*2^b) := mul_le_mul_of_nonneg_right mp (by positivity)
      _ = _ := by simp only [coefficientExponent,pow_add,mul_assoc]
  exact_mod_cast (show ((z i).natAbs:ℝ) ≤ (2:ℝ)^coefficientExponent s b by simpa only [Nat.cast_natAbs,Int.cast_abs] using bound)

private theorem digits_width {d s b} (z : Coeff d) (ds : d ≤ s)
    (digits : ∀ i, (z i).natAbs ≤ 2^b) : zwidth z ≤ vectorWidth s b := by
  have each (i : Fin d) : (z i).natAbs.size+1 ≤ b+2 := by
    have k := Nat.size_le.mpr ((digits i).trans_lt (Nat.pow_lt_pow_right (by decide) (show b<b+1 by omega)))
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  exact Nat.add_le_add_left (sum.trans (Nat.mul_le_mul_right _ ds)) 1

private theorem coefficient_width {m d s b} (B : Mat m d) (h : FullColRank B)
    (hs : width B ≤ s) (z : Coeff d) (mag : FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^b) :
    zwidth z ≤ vectorWidth s (coefficientExponent s b) :=
  digits_width z (by unfold width at hs; omega) (adjoint_coefficients B h hs z mag)

private theorem target_norm {m s} (t : Point m) (ht : pwidth t ≤ s) (hm : m ≤ s) :
    FasterSVP.GDD26.norm t ≤ (2:ℝ)^(2*s) := by
  have each (i : Fin m) : |(t i:ℝ)| ≤ (2:ℝ)^s := by
    have e := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => (t j).num.natAbs.size+(t j).den.size+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have n : (t i).num.natAbs.size ≤ s := by unfold pwidth at ht; omega
    have he : ((t i).num : ℝ) = (t i:ℝ)*(t i).den := by exact_mod_cast (Rat.mul_den_eq_num _).symm
    have den : (1:ℝ) ≤ (t i).den := by exact_mod_cast (t i).den_pos
    calc
      _ ≤ |(t i:ℝ)| * (t i).den := le_mul_of_one_le_right (abs_nonneg _) den
      _ = |((t i).num:ℝ)| := by rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (t i).den)]
      _ ≤ _ := by
        have small : (((t i).num.natAbs:ℕ):ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (Nat.size_le.mp n).le
        simpa only [Nat.cast_natAbs,Int.cast_abs] using small
  have sq : (normSq t:ℝ) ≤ (m:ℝ)*((2:ℝ)^s)^2 := by
    simp only [normSq,Rat.cast_sum,Rat.cast_pow]
    calc
      _ ≤ ∑ _i : Fin m, ((2:ℝ)^s)^2 := Finset.sum_le_sum (fun i _ =>
        (sq_abs (t i:ℝ)) ▸ pow_le_pow_left₀ (abs_nonneg _) (each i) 2)
      _ = _ := by simp
  have mp : (m:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast hm.trans (Nat.lt_two_pow_self : s < 2^s).le
  have p : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  unfold FasterSVP.GDD26.norm
  rw [Real.sqrt_le_left (by positivity),two_mul,pow_add]
  nlinarith [mul_le_mul_of_nonneg_right mp (sq_nonneg ((2:ℝ)^s)),
    mul_nonneg (show 0 ≤ (2:ℝ)^s-1 by linarith) (pow_nonneg (show (0:ℝ) ≤ 2^s by positivity) 3)]

private theorem residual_width {m d s b} (B : Mat m d) (hs : width B ≤ s)
    (t : Point m) (ht : pwidth t ≤ s) (z : Coeff d)
    (mag : FasterSVP.GDD26.norm (t+position B z) ≤ (2:ℝ)^b) :
    pwidth (t+position B z) ≤ residualWidth s b := by
  let D := ∏ i, (t i).den
  have dp : 0 < D := Finset.prod_pos (fun i _ => (t i).den_pos)
  have dsize : D.size ≤ s+1 := by
    have pow : D ≤ 2^(∑ i, (t i).den.size) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun _ _ => (Nat.lt_size_self _).le
    have sum := Finset.sum_le_sum (s := Finset.univ) (f := fun i => (t i).den.size)
      (g := fun i => (t i).num.natAbs.size+(t i).den.size+1) (fun _ _ => by omega)
    apply Nat.size_le.mpr (pow.trans_lt (Nat.pow_lt_pow_right (by decide) ?_))
    dsimp [pwidth] at ht
    omega
  let v := t+position B z
  have den (i : Fin m) : (v i).den ∣ D*denLcm B := (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (entry_den_dvd_of_mem_lattice B ⟨z,rfl⟩ i))
  have bytes := Encoding.natSize_mul_le D (denLcm B)
  have db := Encoding.denLcm_size_le B
  have sz : size B ≤ s := by unfold width at hs; omega
  have word (i : Fin m) : (v i).num.natAbs.size+(v i).den.size+1 ≤ 2*b+4*(2*s+3)+3 := by
    have e := encRat_length_le_of_abs_le_pow _ (D*denLcm B) b (Nat.mul_pos dp (denLcm_pos _))
      (den i) ((coord_le_norm v i).trans mag)
    rw [Encoding.encRat_length] at e
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => word i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  exact Nat.add_le_add_left (sum.trans (Nat.mul_le_mul_right _ (by (unfold width at hs; omega)))) 1

private theorem facet_norm {m d s} (B : Mat m d) (hs : width B ≤ s) (v : Coeff d) (rel : Relevant B v) :
    FasterSVP.GDD26.norm (position B v) ≤ (2:ℝ)^(3*s) := by
  let u : Coeff d := fun i => v i % 2
  have scorele : normSq (position B v) ≤ normSq (position B u) := by
    by_cases e : u=v
    · exact e ▸ le_rfl
    by_cases e' : u= -v
    · rw [e',position_neg]; simp [normSq]
    simpa [score] using (rel.2 u (by simp [u,parity]) e e').le
  apply (Real.sqrt_le_sqrt (Rat.cast_le (K := ℝ) |>.mpr scorele)).trans
  change FasterSVP.GDD26.norm (position B u) ≤ _
  rw [← norm_toE]
  unfold position
  rw [toE_mulVec]
  have dim : (d:ℝ) ≤ (2:ℝ)^s := by
    exact_mod_cast (show d ≤ s by dsimp [width] at hs; omega).trans (Nat.lt_two_pow_self : s < 2^s).le
  calc
    _ ≤ ∑ i, ‖(((u i : ℤ) : ℚ) : ℝ) • toE (col B i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (2:ℝ)^(2*s) := by
      apply Finset.sum_le_sum
      intro i _
      rw [_root_.norm_smul,Real.norm_eq_abs,norm_toE]
      have bit : u i=0 ∨ u i=1 := by dsimp [u]; omega
      rcases bit with b | b <;> simp [b,input_columns B s hs i]
    _ = d * (2:ℝ)^(2*s) := by simp
    _ ≤ 2^s*(2:ℝ)^(2*s) := mul_le_mul_of_nonneg_right dim (by positivity)
    _ = _ := by rw [← pow_add,show s+2*s=3*s by omega]

private theorem face_level_bound {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d))
    (hv : Facets B V) (t : Point m) (hs : width B ≤ s) (ht : pwidth t ≤ s) :
    (⌈(face B t V).out.1⌉₊).size+1 ≤ 8*(s+1) := by
  have maxRatio : (face B t V).out.1 ≤ (2:ℚ)^(3*s+2) := by
    rcases (face_spec B t V).2.2 with zero | ⟨vMem,eq⟩
    · rw [zero]; exact (pow_pos (by norm_num) _).le
    let v := (face B t V).out.2
    let y := position B v
    let c := FasterSVP.GDD26.norm y
    have pos : 0 < normSq y := vec_pos h ((hv.2 v).mp vMem).1
    have cp : 0 < c := Real.sqrt_pos.mpr (by exact_mod_cast pos)
    have csq : c^2 = (normSq y : ℝ) := Real.sq_sqrt (by exact_mod_cast pos.le)
    have den : (denLcm B : ℝ) ≤ (2:ℝ)^(s+1) := by
      have e := Encoding.denLcm_size_le B
      exact_mod_cast (Nat.size_le.mp (show (denLcm B).size ≤ s+1 by dsimp [width] at hs; omega)).le
    obtain ⟨k,ek⟩ := cleared_normSq B v
    change (k : ℚ) = (denLcm B : ℚ)^2*normSq y at ek
    have kp : 0 < k := by exact_mod_cast (ek.trans_gt (mul_pos (sq_pos_of_pos (by exact_mod_cast denLcm_pos B)) pos))
    have one : 1 ≤ (denLcm B : ℝ)*c := by
      apply (sq_le_sq₀ zero_le_one (mul_nonneg (by positivity) cp.le)).mp
      rw [one_pow,mul_pow,csq]
      exact_mod_cast (show (1:ℚ) ≤ _ from (show (1:ℚ) ≤ k by exact_mod_cast kp).trans_eq ek)
    have cs : ((t ⬝ᵥ y:ℚ):ℝ) ≤ FasterSVP.GDD26.norm t*c := by
      rw [← inner_toE,← norm_toE t,show c = ‖toE y‖ from (norm_toE y).symm]
      exact real_inner_le_norm _ _
    have tn := target_norm t ht (by dsimp [width] at hs; omega : m ≤ s)
    have small : 1 ≤ (2:ℝ)^(s+1)*c := one.trans (mul_le_mul_of_nonneg_right den cp.le)
    rw [eq,facetRatio]
    change 2*(t ⬝ᵥ y)/normSq y ≤ _
    apply (div_le_iff₀ pos).mpr
    have e : 2*((t ⬝ᵥ y : ℚ):ℝ) ≤ (2:ℝ)^(3*s+2)*c^2 := by
      calc
        _ ≤ 2*((2:ℝ)^(2*s)*c) := by gcongr; exact cs.trans (mul_le_mul_of_nonneg_right tn cp.le)
        _ ≤ 2*(2^(2*s)*c)*(2^(s+1)*c) := le_mul_of_one_le_right (by positivity) small
        _ = _ := by rw [show 3*s+2=(2*s+1)+(s+1) by omega,pow_add (2:ℝ) (2*s+1) (s+1),pow_succ (2:ℝ) (2*s)]; ring
    rw [csq] at e
    exact_mod_cast e
  have ceil : ⌈(face B t V).out.1⌉₊ ≤ 2^(3*s+2) := Nat.ceil_le.mpr (by exact_mod_cast maxRatio)
  have len := Nat.size_le.mpr (ceil.trans_lt (Nat.pow_lt_pow_right (by decide) (show 3*s+2 < 3*s+3 by omega)))
  omega

/-- A scan makes at most n charges of the given width, including the maximum
width recorded by the very same run. -/
private structure Scan {α} (r : Run α) (w n : ℕ) : Prop where
  work : r.work ≤ n*arithmeticFee w
  peak : r.peak ≤ w

private theorem fee_positive (w : ℕ) : 1 ≤ arithmeticFee w := by change 0 < 64*(w+2)^8; positivity

private theorem Scan.pure {α} (x : α) (w : ℕ) : Scan (pure x : Run α) w 0 := by
  exact ⟨by simp [Pure.pure,paid,Run.work],Nat.zero_le _⟩

private theorem Scan.charge {α w v} (x : α) (hv : v ≤ w) : Scan (arithmetic v x) w 1 := by
  exact ⟨by simpa only [arithmetic,Run.work,List.map_nil,List.sum_nil,Nat.add_zero,one_mul] using fee_mono hv,hv⟩

private theorem Scan.paid {α} (x : α) (w n : ℕ) : Scan (paid n x) w n :=
  ⟨by change n+0 ≤ n*arithmeticFee w; simpa only [Nat.add_zero] using
        Nat.le_mul_of_pos_right n (fee_positive w),Nat.zero_le _⟩

private theorem Scan.mono {α w n n'} {r : Run α} (h : Scan r w n) (hs : n ≤ n') :
    Scan r w n' := ⟨h.work.trans (Nat.mul_le_mul_right _ hs),h.peak⟩

private theorem Scan.bind {α β} {r : Run α} {f : α → Run β} {w n k}
    (x : Scan r w n) (y : Scan (f r.out) w k) : Scan (r >>= f) w (n+k) := by
  have e : (r >>= f).work = r.work+(f r.out).work := by
    simp only [Bind.bind,Run.work,List.map_append,List.sum_append]; omega
  exact ⟨e ▸ (Nat.add_le_add x.work y.work).trans_eq (Nat.add_mul ..).symm,max_le x.peak y.peak⟩

private theorem fold_scan {α β} (L : List α) (f : β → α → Run β) (P : β → Prop) {w n}
    (step : ∀ x ∈ L, ∀ a, P a → P (f a x).out ∧ Scan (f a x) w n) (a : β) (pa : P a) :
    P (L.foldlM f a).out ∧ Scan (L.foldlM f a) w (L.length*n) := by
  induction L generalizing a with
  | nil => exact ⟨pa,by simpa only [List.foldlM_nil,List.length_nil,Nat.zero_mul] using Scan.pure a w⟩
  | cons x L ih =>
    have se := step x (by simp) a pa
    have tail := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) _ se.1
    refine ⟨tail.1,?_⟩
    rw [List.foldlM_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact se.2.bind tail.2

private theorem face_scan {m d w} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (bound : ∀ v ∈ V, width B+pwidth t+zwidth v ≤ w) : Scan (face B t V) w V.length := by
  unfold face
  let f := fun (best : ℚ × Coeff d) (v : Coeff d) =>
    let a := position B v
    let ratio := 2*(t ⬝ᵥ a)/normSq a
    arithmetic (width B+pwidth t+zwidth v) (if best.1 < ratio then (ratio,v) else best)
  simpa only [Nat.mul_one] using
    (fold_scan V f (fun _ => True) (w := w) (n := 1)
      (fun v hv a _ => ⟨trivial,Scan.charge _ (bound v hv)⟩) (0,0) trivial).2

private theorem walk_nonincrease {m d} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d))
    (hv : Facets B V) (t : Point m) (z : Coeff d) (k : ℕ)
    (move : (k:ℚ) < (face B (t+position B z) V).out.1) :
    FasterSVP.GDD26.norm (t+position B (z-(k:ℤ) • (face B (t+position B z) V).out.2)) ≤
      FasterSVP.GDD26.norm (t+position B z) := by
  let x := t+position B z
  let p := (face B x V).out
  change (k:ℚ) < p.1 at move
  rcases (face_spec B x V).2.2 with zero | ⟨mem,eq⟩
  · change p = (0,0) at zero
    rw [zero] at move
    exact False.elim (not_lt_of_ge (Nat.cast_nonneg k) move)
  change p.1 = 2*(x ⬝ᵥ position B p.2)/normSq (position B p.2) at eq
  have cut := (lt_div_iff₀ (vec_pos h ((hv.2 _).mp mem).1)).mp (move.trans_eq eq)
  apply Real.sqrt_le_sqrt
  apply Rat.cast_le.mpr
  change normSq (t+position B (z-(k:ℤ) • p.2)) ≤ normSq x
  rw [position_sub,position_smul,Int.cast_natCast,← add_sub_assoc]
  change normSq (x-(k:ℚ) • position B p.2) ≤ normSq x
  rw [norm_sub_scale]
  nlinarith only [mul_le_mul_of_nonneg_left cut.le (Nat.cast_nonneg k : 0 ≤ (k:ℚ))]

private theorem walk_budget {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d)) (hv : Facets B V)
    (t : Point m) (ws : width B ≤ s) (ts : pwidth t ≤ s) (k : ℕ) (ks : k.size ≤ 8*(s+1)+1)
    (f : ℕ) (z : Coeff d) (mag : FasterSVP.GDD26.norm (t+position B z) ≤ (2:ℝ)^(2*s)) :
    let r := walk B V t k f z
    FasterSVP.GDD26.norm (t+position B r.out) ≤ (2:ℝ)^(2*s) ∧ Scan r (walkWords s) (f*(V.length+1)+1) := by
  induction f generalizing z with
  | zero => exact ⟨mag,by simpa only [walk,Nat.zero_mul,Nat.zero_add] using Scan.paid z (walkWords s) 1⟩
  | succ f ih =>
    let x := t+position B z
    let p := (face B x V).out
    let v := p.2
    let K := vectorWidth s (coefficientExponent s (3*s+1))
    have zn : FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^(3*s+1) := by
      have subtract : toE (position B z) = toE x-toE t := by
        rw [← toE_sub]; congr 1; dsimp [x]; abel
      rw [← norm_toE,subtract]
      apply (norm_sub_le _ _).trans
      rw [norm_toE,norm_toE]
      have tn := target_norm t ts (by dsimp [width] at ws; omega : m ≤ s)
      calc
        _ ≤ 2^(2*s)+2^(2*s) := add_le_add mag tn
        _ = (2:ℝ)^(2*s+1) := by rw [pow_succ]; ring
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have zw : zwidth z ≤ K := coefficient_width B h ws z zn
    have normF (a) (ha : a ∈ V) : zwidth a ≤ K := coefficient_width B h ws a
      ((facet_norm B ws a ((hv.2 a).mp ha)).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    have vw : zwidth v ≤ K := by
      rcases (face_spec B x V).2.2 with e | ⟨mem,_⟩
      · change _ ≤ vectorWidth s _
        have zero : v = 0 := congrArg Prod.snd e
        rw [zero]
        apply digits_width _ (by unfold width at ws; omega)
        simp
      · exact normF _ mem
    have xx : pwidth x ≤ residualWidth s (2*s) := residual_width B ws t ts z mag
    have fw := face_scan B x V (w := walkWords s) (fun a ha => by
      have := normF a ha
      change _ ≤ s+residualWidth s (2*s)+8*(s+1)+2*K+10
      omega)
    let words := width B+pwidth x+k.size+zwidth z+zwidth v
    have bw : words ≤ walkWords s := by
      change _ ≤ s+residualWidth s (2*s)+8*(s+1)+2*K+10
      dsimp only [words]; omega
    dsimp only
    by_cases move : (k:ℚ)<p.1
    · let y := z-(k:ℤ) • v
      have data := ih y ((walk_nonincrease B h V hv t z k move).trans mag)
      have se := (Scan.charge () bw).bind (f := fun _ => walk B V t k f y) data.2
      have run := fw.bind (f := fun q => do
        let _ ← arithmetic (width B+pwidth x+k.size+zwidth z+zwidth q.2) ()
        if (k:ℚ)<q.1 then walk B V t k f (vectorView (z-(k:ℤ) • q.2)).read else pure z) (by
          change Scan (do let _ ← arithmetic words (); if (k:ℚ)<p.1 then _ else _) _ _
          rw [ite_eq_left move,view_value]
          exact se)
      constructor
      · rw [walk_output,ite_eq_left move]
        exact data.1
      · rw [walk]; exact run.mono (by rw [Nat.succ_mul]; omega)
    · let w := walkWords s
      have se := (Scan.charge () bw).bind (f := fun _ => (pure z : Run (Coeff d))) (Scan.pure z w)
      have run := fw.bind (f := fun q => do
        let _ ← arithmetic (width B+pwidth x+k.size+zwidth z+zwidth q.2) ()
        if (k:ℚ)<q.1 then walk B V t k f (vectorView (z-(k:ℤ) • q.2)).read else pure z) (by
          change Scan (do let _ ← arithmetic words (); if (k:ℚ)<p.1 then _ else _) _ _
          rw [ite_eq_right move]
          exact se)
      constructor
      · rw [walk_output,ite_eq_right move]; exact mag
      · rw [walk]; exact run.mono (by rw [Nat.succ_mul]; omega)

private theorem cvp_scan {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d)) (hv : Facets B V)
    (t : Point m) (ws : width B ≤ s) (ts : pwidth t ≤ s) :
    Scan (cvp B V t) (walkWords s) (4^d*(64*(s+1))) ∧
    FasterSVP.GDD26.norm (t+position B (cvp B V t).out) ≤ (2:ℝ)^(2*s) := by
  let levels := (⌈(face B t V).out.1⌉₊).size+1
  let indices := (List.range levels).reverse
  let P := fun z => FasterSVP.GDD26.norm (t+position B z) ≤ (2:ℝ)^(2*s)
  let N := 2^d*(V.length+1)+1
  have nl := face_level_bound B h V hv t ws ts
  have tn := target_norm t ts (by dsimp [width] at ws; omega : m ≤ s)
  have init : P 0 := by simpa only [P,position_zero,add_zero] using tn
  have ss := fold_scan indices (fun z i => walk B V t (2^i) (2^d) z) P
    (w := walkWords s) (n := N) (fun i hi z hz => by
      have le := List.mem_range.mp (List.mem_reverse.mp hi)
      have bs : ((2:ℕ)^i).size ≤ 8*(s+1)+1 := by
        apply Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) ?_)
        change _ < levels at le
        change levels ≤ _ at nl
        omega
      exact walk_budget B h V hv t ws ts _ bs _ z hz) 0 init
  have fc := face_scan B t V (w := walkWords s) (fun v hm => by
    have len := coefficient_width B h ws v ((facet_norm B ws v ((hv.2 v).mp hm)).trans
      (pow_le_pow_right₀ (by norm_num) (show 3*s ≤ 3*s+1 by omega)))
    dsimp only [walkWords]; omega)
  have run : Scan (cvp B V t) (walkWords s) (V.length+indices.length*N) := by
    unfold cvp
    exact fc.bind ss.2
  refine ⟨run.mono ?_,ss.1⟩
  have c := facet_count h hv
  have pos : 1 ≤ 2^d := Nat.one_le_two_pow
  have small : V.length ≤ 2*2^d := by omega
  have len : indices.length ≤ 8*(s+1) := by simpa [indices,levels] using nl
  have N_le : N ≤ 4*(2^d*2^d) := by
    have := Nat.mul_le_mul_left (2^d) (Nat.add_le_add_right small 1)
    dsimp [N]
    nlinarith [Nat.mul_le_mul pos pos,Nat.mul_le_mul_left (2^d) pos]
  have r := Nat.mul_le_mul len N_le
  rw [show (4:ℕ)^d = 2^d*2^d by rw [← mul_pow]; rfl]
  nlinarith [Nat.mul_le_mul_left (2^d) pos, mul_nonneg (Nat.zero_le s) (Nat.zero_le (2^d*2^d))]

open private slot slot_set slot_empty pop_spec PopSpec from LinftySVP.Layered.Proofs.C5.Voronoi

private def enumWords {α : Type} [CommSemiring α] (s : α) :=
  walkWords s + 2*s + 3*vectorWidth s (s+1+coefficientExponent s (3*s+1))+10

private def BoundedTable {d} (A : Table d) (P : Coeff d → Prop) : Prop :=
  A.size = 2^d ∧ ∀ j z b, slot A j = some (z,b) → P z

private theorem table_weaken {d} {A : Table d} {P Q : Coeff d → Prop}
    (t : BoundedTable A P) (le : ∀ z, P z → Q z) : BoundedTable A Q :=
  ⟨t.1,fun j z b e => le z (t.2 j z b e)⟩

private theorem table_empty {d} (P : Coeff d → Prop) :
    BoundedTable (Array.replicate (2^d) none) P :=
  ⟨by simp,fun j z b e => by rw [slot_empty] at e; contradiction⟩

private theorem table_write {d} {A : Table d} {P : Coeff d → Prop} (t : BoundedTable A P)
    (j : ℕ) (z : Coeff d) (b : Bool) (pz : P z) : BoundedTable (A.setIfInBounds j (some (z,b))) P := by
  by_cases index : j < A.size
  · refine ⟨by simpa using t.1,?_⟩
    intro k v c e
    rw [slot_set A index] at e
    split at e
    · obtain rfl : z=v := congrArg Prod.fst (Option.some.inj e)
      exact pz
    · exact t.2 _ _ _ e
  · simpa only [Array.setIfInBounds, dite_eq_right index] using t

private theorem values_size {d} (A : Table d) : (tableValues A).length ≤ A.size := by
  simpa only [tableValues,← Array.length_toList] using List.length_filterMap_le
    (f := fun x : Option (Coeff d × Bool) => x.map Prod.fst) (l := A.toList)

private theorem table_values {d} {A : Table d} {P : Coeff d → Prop} (t : BoundedTable A P)
    (z : Coeff d) (mem : z ∈ tableValues A) : P z := by
  obtain ⟨o,ho,em⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ho
  cases o with
  | none => contradiction
  | some p =>
    obtain ⟨v,b⟩ := p
    obtain rfl : v=z := Option.some.inj em
    apply t.2 j v b
    simp [slot,← Array.getElem?_toList,hj]

private theorem fold_charge {α β} (xs : List α) (f : β → α → Run β) (a : β) {w n}
    (each : ∀ x ∈ xs, ∀ y, Scan (f y x) w n) : Scan (xs.foldlM f a) w (xs.length*n) :=
  (fold_scan xs f (fun _ => True) (fun x hx y _ => ⟨trivial,each x hx y⟩) a trivial).2

private theorem pop_charge {m d w} (B : Mat m d) (t : Point m) (A : Table d)
    (each : ∀ j z b, slot A j = some (z,b) → width B+pwidth t+zwidth z ≤ w) :
    Scan (popIndex B t A) w (A.size*2) := by
  unfold popIndex
  conv_rhs => rw [← List.length_range (n := A.size)]
  apply fold_charge
  intro j _ y
  cases old : A[j]?.join with
  | none => exact Scan.paid _ _ 2
  | some p =>
    obtain ⟨z,b⟩ := p
    cases b
    · exact Scan.paid _ _ 2
    · exact (Scan.charge _ (each j z true old)).mono (by decide)

private def Digits {d} (z : Coeff d) (n : ℕ) := ∀ i, (z i).natAbs ≤ n
private def enumDigit (s : ℕ) := 2^coefficientExponent s (3*s+1)

private theorem enum_width {d s k} (z : Coeff d) (b : Digits z (k*enumDigit s)) (hd : d ≤ s)
    (hk : k ≤ 2^d+1) : zwidth z ≤ vectorWidth s (s+1+coefficientExponent s (3*s+1)) := by
  apply digits_width z hd
  intro i
  rw [pow_add]
  apply (b i).trans (Nat.mul_le_mul_right _ ?_)
  have p : 1 ≤ 2^s := Nat.one_le_two_pow
  have q : 2^d ≤ 2^s := Nat.pow_le_pow_right (by decide) hd
  rw [pow_succ]
  omega

private theorem enum_loop_scan {m d s} (B : Mat m d) (V : List (Coeff d)) (t : Point m)
    (ws : width B ≤ s) (ts : pwidth t ≤ s) (fac : ∀ v ∈ V, Digits v (enumDigit s))
    (n k : ℕ) (room : k+n ≤ 2^d+1) (A : Table d) (valid : BoundedTable A (fun z => Digits z (k*enumDigit s))) :
    let r := enumerateLoop B V t n A
    BoundedTable r.out (fun z => Digits z ((k+n)*enumDigit s)) ∧
      Scan r (enumWords s) (n*(2*(2^d)+V.length)+1) := by
  let W := vectorWidth s (s+1+coefficientExponent s (3*s+1))
  have dim : d ≤ s := by unfold width at ws; omega
  induction n generalizing k A with
  | zero => exact ⟨by simpa only [enumerateLoop,Nat.add_zero,paid] using valid,
      by simpa only [enumerateLoop,Nat.zero_mul,Nat.zero_add] using Scan.paid A (enumWords s) 1⟩
  | succ n ih =>
    have getW (j z b) (e : slot A j = some (z,b)) : zwidth z ≤ W :=
      enum_width z (valid.2 _ _ _ e) dim (by omega)
    have pop := pop_charge B t A (w := enumWords s) (fun j z b e => by
      have := getW j z b e
      change _ ≤ walkWords s+2*s+3*W+10
      omega)
    have spec := pop_spec B t A
    let data := popIndex B t A
    let body : Option (ℕ × ℚ × Coeff d) → Run (Table d) := fun v => match v with
      | none => pure A
      | some (j,q,z) => do
        let T ← V.foldlM (relax B t z q) (A.setIfInBounds j (some (z,false)))
        enumerateLoop B V t n T
    change BoundedTable (body data.out).out _ ∧ Scan (data >>= body) _ _
    cases e : data.out with
    | none =>
      refine ⟨table_weaken valid (fun z b i => (b i).trans (Nat.mul_le_mul_right _ (by omega))),?_⟩
      apply (pop.bind (by (rw [e]; exact Scan.pure A _))).mono
      rw [valid.1,Nat.succ_mul]; omega
    | some p =>
      obtain ⟨j,q,u⟩ := p
      change PopSpec B t A _ data.out at spec
      rw [e] at spec
      have src := valid.2 j u true spec.1
      have uw := getW j u true spec.1
      let Q := fun z : Coeff d => Digits z ((k+1)*enumDigit s)
      have start : BoundedTable (A.setIfInBounds j (some (u,false))) Q :=
        table_weaken (table_write valid j u false src) (fun z b i => (b i).trans (Nat.mul_le_mul_right _ (by omega)))
      have scan (v) (mem : v ∈ V) (T : Table d) (ok : BoundedTable T Q) :
          BoundedTable (relax B t u q T v).out Q ∧ Scan (relax B t u q T v) (enumWords s) 1 := by
        have small := fac v mem
        have vw : zwidth v ≤ W := enum_width (k := 1) v (by simpa using small) dim (by omega)
        have add : Q (u+v) := by
          intro i
          change (u i+v i).natAbs ≤ _
          exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add (src i) (small i)).trans_eq
            (by rw [Nat.add_mul,one_mul]))
        have oldW : ((slot T (parity (u+v))).map (fun p => zwidth p.1)).getD 0 ≤ W := by
          cases old : slot T (parity (u+v)) with
          | none => exact Nat.zero_le _
          | some p => exact enum_width p.1 (ok.2 _ _ _ old) dim (by omega)
        unfold relax
        rw [view_value]
        refine ⟨?_, Scan.charge _ ?_⟩
        · change BoundedTable (if _ then T.setIfInBounds _ (some (u+v,true)) else T) Q
          generalize (_ && _) = tag
          cases tag
          · exact ok
          · exact table_write ok _ _ _ add
        · change width B+pwidth t+zwidth u+zwidth v+
            ((slot T (parity (u+v))).map (fun p => zwidth p.1)).getD 0 ≤ walkWords s+2*s+3*W+10
          omega
      have swe := fold_scan V (relax B t u q) (fun T => BoundedTable T Q) scan _ start
      obtain ⟨rv,rs⟩ := ih (k+1) (by omega) _ swe.1
      have tr := swe.2.bind (f := fun T => enumerateLoop B V t n T) rs
      have bt : Scan (body data.out) (enumWords s) (V.length*1+(n*(2*2^d+V.length)+1)) := by rw [e]; exact tr
      refine ⟨by simpa only [body,Bind.bind,show k+n.succ=k+1+n by omega] using rv,(pop.bind bt).mono ?_⟩
      rw [valid.1,Nat.mul_one]; nlinarith only

private theorem Scan.widen {α} {r : Run α} {w w' n} (h : Scan r w n) (le : w ≤ w') :
    Scan r w' n := ⟨h.work.trans (Nat.mul_le_mul_left _ (fee_mono le)),h.peak.trans le⟩

private theorem enumerate_scan {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d))
    (hv : Facets B V) (t : Point m) (ws : width B ≤ s) (ts : pwidth t ≤ s) :
    let r := enumerate B V t
    Scan r (enumWords s) (4^d*(80*(s+1))) ∧ r.out.length ≤ 2^d ∧
    ∀ z ∈ r.out, zwidth z ≤ vectorWidth s (s+1+coefficientExponent s (3*s+1)) := by
  let z := (cvp B V t).out
  let A : Table d := Array.replicate (2^d) none
  have seed := cvp_scan B h V hv t ws ts
  have dim : d ≤ s := by dsimp [width] at ws; omega
  have tn := target_norm t ts (by dsimp [width] at ws; omega : m ≤ s)
  have mag : FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^(3*s+1) := by
    have subtract : toE (position B z) = toE (t+position B z)-toE t := by
      rw [← toE_sub]; congr 1; abel
    rw [← norm_toE,subtract]
    apply (norm_sub_le _ _).trans
    rw [norm_toE,norm_toE]
    calc
      _ ≤ 2^(2*s)+2^(2*s) := add_le_add seed.2 tn
      _ = (2:ℝ)^(2*s+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have fac (v) (hm : v ∈ V) : Digits v (enumDigit s) :=
    adjoint_coefficients B h ws v ((facet_norm B ws v ((hv.2 _).mp hm)).trans
      (pow_le_pow_right₀ (by norm_num) (show 3*s ≤ 3*s+1 by omega)))
  have init : BoundedTable (A.setIfInBounds (parity z) (some (z,true))) (fun v => Digits v (1*enumDigit s)) :=
    table_write (table_empty _) _ _ _ (by simpa only [one_mul,Digits,enumDigit] using adjoint_coefficients B h ws z mag)
  obtain ⟨valid,scan⟩ := enum_loop_scan B V t ws ts fac (2^d) 1 (by omega) _ init
  let T := (enumerateLoop B V t (2^d) (A.setIfInBounds (parity z) (some (z,true)))).out
  change BoundedTable T _ at valid
  have done := scan.bind (f := fun T => (pure (tableValues T) : Run _)) (Scan.pure _ (enumWords s))
  have body : Scan (enumerateFrom B V t z) (enumWords s) _ :=
    (Scan.paid () (enumWords s) (4*2^d+d+1)).bind
      (f := fun _ => do
        let T ← enumerateLoop B V t (2^d) (A.setIfInBounds (parity z) (some (z,true)))
        pure (tableValues T)) done
  have wide : walkWords s ≤ enumWords s := by dsimp only [enumWords]; omega
  refine ⟨((seed.1.widen wide).bind body).mono ?_,(values_size T).trans valid.1.le,?_⟩
  · have len : V.length ≤ 2*2^d := by have := facet_count h hv; omega
    have op := Nat.mul_le_mul_left (2^d) (Nat.add_le_add_left len (2*2^d))
    rw [show (4:ℕ)^d=2^d*2^d by rw [← mul_pow]; rfl]
    have hp : 1 ≤ 2^d := Nat.one_le_two_pow
    have pp : 1 ≤ 2^d*2^d := Nat.mul_le_mul hp hp
    nlinarith [Nat.mul_le_mul_left (2^d) hp,Nat.mul_le_mul_left s pp]
  · intro v mem
    exact enum_width v (table_values valid v mem) dim (by omega)

open private ArithmeticProof.gs_pos ArithmeticProof.prefix_succ from LinftySVP.Layered.Proofs.C5.Arithmetic
open private indexed_empty Indexed Covers covers_le layer_lower layer_at insert_layer parity_snoc position_snoc run_fold
  offer layer_insert_value from LinftySVP.Layered.Proofs.C5.Voronoi
open private block_zero leading from LinftySVP.Layered.Proofs.C5.Slide

private def layerLog {α : Type} [CommSemiring α] (s : α) := 6*s*s+7*s+3
private def layerInput {α : Type} [CommSemiring α] (s : α) := s+1+s*(s+2*(layerLog s+1)+5)
private def enumWidth {α : Type} [CommSemiring α] (s : α) := vectorWidth s (s+1+coefficientExponent s (3*s+1))
private def layerEntry {α : Type} [CommSemiring α] (s : α) := enumWidth (layerInput s)+layerLog s+2
private def layerWords {α : Type} [CommSemiring α] (s : α) := enumWords (layerInput s)+s+2*layerEntry s
private def layerSteps {α : Type} [CommSemiring α] (s : α) := 80*(layerInput s+1)+10

private theorem layer_log_bound {m r s} (B : Mat m (r+1)) (h : FullColRank B) (ws : width B ≤ s) :
    layerFuel B ≤ 2^layerLog s := by
  let j := Fin.last r
  let D := denominator B
  let g := gsSq B j
  have gp : 0 < g := ArithmeticProof.gs_pos B h j
  have dim : r+1 ≤ s := by dsimp [width] at ws; omega
  have dd : (D:ℚ) ≤ (2:ℚ)^s := by
    exact_mod_cast (denominator_le_bits B).trans (Nat.pow_le_pow_right (by decide)
      (show size B ≤ s by dsimp [width] at ws; omega))
  let b := 6*s*s
  have vb : prefixVolume D B r ≤ (2:ℚ)^b :=
    ((initial_volume_bounds B h).1 r).trans (pow_le_pow_right₀ (by norm_num) (by dsimp [b]; gcongr))
  have exp : 1 ≤ (2:ℚ)^(b+2*s)*g := by
    obtain ⟨n,hn,eq⟩ := prefix_integer B h (r+1) le_rfl
    have step := ArithmeticProof.prefix_succ B D j
    change prefixVolume D B (r+1) = prefixVolume D B r*((D:ℚ)^2*g) at step
    calc
      (1:ℚ) ≤ n := by exact_mod_cast hn
      _ = _ := eq.symm.trans step
      _ ≤ (2:ℚ)^b*((2^s)^2*g) := by gcongr
      _ = _ := by rw [← pow_mul,show s*2=2*s by omega,pow_add]; ring
  have each (i : Fin (r+1)) : gsSq B i ≤ (2:ℚ)^(4*s) := by
    have mag := (gs_le_column B h i).trans (input_columns B s ws i)
    have sq := pow_le_pow_left₀ (norm_nonneg _) mag 2
    rw [← gs_real,← pow_mul,show 2*s*2=4*s by omega] at sq
    exact_mod_cast sq
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have mp : ((r+1:ℕ):ℚ) ≤ (2:ℚ)^s := by exact_mod_cast dim.trans (Nat.lt_two_pow_self : s<2^s).le
  have total : (∑ i, gsSq B i) ≤ (2:ℚ)^(5*s) := by
    apply sum.trans
    calc
      _ ≤ 2^s*(2:ℚ)^(4*s) := mul_le_mul_of_nonneg_right mp (by positivity)
      _ = _ := by rw [← pow_add,show s+4*s=5*s by omega]
  have ratio : (∑ i, gsSq B i)/g ≤ (2:ℚ)^(b+7*s) := by
    apply (div_le_iff₀ gp).mpr
    calc
      _ ≤ _ := total
      _ ≤ (2:ℚ)^(5*s)*(2^(b+2*s)*g) := le_mul_of_one_le_right (by positivity) exp
      _ = _ := by rw [← mul_assoc,← pow_add,show 5*s+(b+2*s)=b+7*s by omega]
  have ceil : ⌈(∑ i, gsSq B i)/g⌉₊ ≤ 2^(b+7*s) := Nat.ceil_le.mpr (by exact_mod_cast ratio)
  have root := (Nat.sqrt_le_self _).trans ceil
  change Nat.sqrt ⌈(∑ i, gsSq B i)/g⌉₊ + 3 ≤ 2^(b+7*s+3)
  rw [pow_add]
  have hp : 1 ≤ 2^(b+7*s) := Nat.one_le_two_pow
  omega

private theorem init_width {m r} (B : Mat m (r+1)) : width (initCols B) ≤ width B := by
  have rows := size_column_block_le B Fin.castSucc (Fin.castSucc_injective _) (Nat.le_succ r)
  unfold width; change m+r+size (initCols B)+1 ≤ _
  change size (initCols B) ≤ size B at rows
  omega

private theorem layer_target_width {m r s} (B : Mat m (r+1)) (h : FullColRank B) (ws : width B ≤ s)
    (i : ℕ) (lim : i ≤ layerFuel B) : pwidth ((i:ℚ) • col B (Fin.last r)) ≤ layerInput s := by
  have bits := Nat.size_le.mpr ((lim.trans (layer_log_bound B h ws)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (show layerLog s < layerLog s+1 by omega)))
  have colw := encVec_col_le_size B (Fin.last r)
  rw [length_encVec] at colw
  let v := (i:ℚ) • col B (Fin.last r)
  have word (j : Fin m) : (v j).num.natAbs.size+(v j).den.size+1 ≤ s+2*(layerLog s+1)+5 := by
    have a := Finset.single_le_sum (s := Finset.univ) (f := fun j => (encRat (col B (Fin.last r) j)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have e := Encoding.encRat_nat_mul_length_le i (col B (Fin.last r) j)
    change (encRat (v j)).length ≤ _ at e
    rw [Encoding.encRat_length] at e
    dsimp [width] at ws
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => word j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have ms : m ≤ s := by dsimp [width] at ws; omega
  have endBound := sum.trans (Nat.mul_le_mul_right _ ms)
  change 1+(∑ j, ((v j).num.natAbs.size+(v j).den.size+1)) ≤ s+1+_
  omega

private theorem parity_surjective {d} (j : ℕ) (hj : j < 2^d) : ∃ z : Coeff d, parity z = j := by
  induction d generalizing j with
  | zero =>
    refine ⟨0,?_⟩
    simp [parity] 
    omega
  | succ d ih =>
    rw [pow_succ] at hj
    by_cases h : j < 2^d
    · obtain ⟨v,ev⟩ := ih j h
      exact ⟨Fin.snoc v (0:ℤ),by rw [parity_snoc,ev]; simp⟩
    · obtain ⟨v,ev⟩ := ih (j-2^d) (by omega)
      refine ⟨Fin.snoc v (1:ℤ),?_⟩
      rw [parity_snoc,ev]; simp; omega

private theorem layer_done_of_slots {m r} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ)
    (all : ∀ j < A.size, ∃ w b, slot A j = some (w,b) ∧ score B 0 w ≤ lo) :
    (layerDone B A lo).out = true := by
  have good (x) (mem : x ∈ A.toList) : ∃ w b, x = some (w,b) ∧ score B 0 w ≤ lo := by
    obtain ⟨j,ej⟩ := List.mem_iff_getElem?.mp mem
    have hj : j < A.size := by
      obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp ej
      simpa using le
    obtain ⟨w,b,hit,le⟩ := all j hj
    exact ⟨w,b,by simpa [slot,← Array.getElem?_toList,ej] using hit,le⟩
  unfold layerDone
  rw [← Array.foldlM_toList,run_fold]
  generalize A.toList = L at good ⊢
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨w,b,rfl,le⟩ := good x (by simp)
    simpa [arithmetic,le] using ih (fun y hy => good y (List.mem_cons_of_mem _ hy))

private theorem cap_last {m r} (B : Mat m (r+1)) (H : ℕ) (cap : LayerCap B H) (z : Coeff (r+1)) :
    ∃ u, parity u = parity z ∧ score B 0 u ≤ (H:ℚ)^2*gsSq B (Fin.last r) := by
  have eq : block B 0 (r+1) = B := by rw [block_zero B le_rfl]; rfl
  have h := cap (Fin.last r) z
  simpa only [Fin.val_last,eq,score,zero_add] using h

private theorem stop_after_cap {m r} (B : Mat m (r+1)) (h : FullColRank B) {H i : ℕ}
    (cap : LayerCap B H) (lt : H < i) (A : Table (r+1)) (idx : Indexed A)
    (prev : ∀ z, (z (Fin.last r)).natAbs < i → Covers B 0 A z) :
    (layerDone B A ((i:ℚ)^2*gsSq B (Fin.last r))).out = true := by
  let g := gsSq B (Fin.last r)
  have gp : 0 < g := ArithmeticProof.gs_pos B h _
  apply layer_done_of_slots
  intro j hj
  obtain ⟨z,pz⟩ := parity_surjective j (idx.1 ▸ hj)
  obtain ⟨u,pu,su⟩ := cap_last B H cap z
  have le : (u (Fin.last r)).natAbs ≤ H := by
    have sq := (mul_le_mul_iff_left₀ gp).mp ((layer_lower B u).trans su)
    have realSq : ((u (Fin.last r)).natAbs : ℚ)^2 ≤ (H:ℚ)^2 := by simpa only [Nat.cast_natAbs,Int.cast_abs,sq_abs] using sq
    exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp realSq
  obtain ⟨w,b,hit,small⟩ := prev u (le.trans_lt lt)
  rw [pu,pz] at hit
  refine ⟨w,b,hit,small.trans (su.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast lt.le) 2) gp.le

private theorem layer_history_step {m r} (B : Mat m (r+1)) (h : FullColRank B) (V : List (Coeff r))
    (hv : Facets (initCols B) V) (i : ℕ) (A : Table (r+1)) (idx : Indexed A)
    (prev : ∀ z, (z (Fin.last r)).natAbs < i → Covers B 0 A z) :
    let t := (i:ℚ) • col B (Fin.last r)
    let L := (enumerate (initCols B) V t).out
    let T := (L.foldlM (layerInsert B i) A).out
    Indexed T ∧ ∀ z, (z (Fin.last r)).natAbs < i+1 → Covers B 0 T z := by
  dsimp only
  obtain ⟨valid,mono,new⟩ := insert_layer B i _ A idx
  refine ⟨valid,?_⟩
  intro z small
  by_cases prior : (z (Fin.last r)).natAbs < i
  · exact mono z (prev z prior)
  obtain ⟨v,p,eq⟩ := layer_at B i z (by omega)
  obtain ⟨w,mw,pw,lw⟩ := enumerate_correct (init_fullRank h) hv ((i:ℚ) • col B (Fin.last r)) v
  apply covers_le (new w mw)
  · rw [parity_snoc,pw,← parity_snoc,p]
  · apply le_trans _ eq.le
    simpa only [score,zero_add,position_snoc,Int.cast_natCast] using lw

private theorem done_scan {m r s n} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ)
    (bound : BoundedTable A (fun z => zwidth z ≤ n)) (room : width B+n ≤ s) :
    Scan (layerDone B A lo) s (2^(r+1)) := by
  unfold layerDone
  rw [← Array.foldlM_toList]
  have size : 2^(r+1) = A.toList.length*1 := by simp [bound.1]
  conv_rhs => rw [size]
  apply fold_charge
  intro x mem y
  cases x with
  | none => exact Scan.paid _ _ 1
  | some p =>
    obtain ⟨z,b⟩ := p
    obtain ⟨j,eq⟩ := List.mem_iff_getElem?.mp mem
    have e : slot A j = some (z,b) := by simp [slot,← Array.getElem?_toList,eq]
    exact Scan.charge _ ((Nat.add_le_add_left (bound.2 _ _ _ e) _).trans room)

private theorem insert_scan {m r s} (B : Mat m (r+1)) (ws : width B ≤ s) (L : List (Coeff r))
    (i : ℕ) (isz : i.size ≤ layerLog s+1) (lw : ∀ v ∈ L, zwidth v ≤ enumWidth (layerInput s))
    (A : Table (r+1)) (valid : BoundedTable A (fun z => zwidth z ≤ layerEntry s)) :
    let run := L.foldlM (layerInsert B i) A
    BoundedTable run.out (fun z => zwidth z ≤ layerEntry s) ∧ Scan run (layerWords s) L.length := by
  have step (v) (mem : v ∈ L) (T : Table (r+1)) (ok : BoundedTable T (fun z => zwidth z ≤ layerEntry s)) :
      BoundedTable (layerInsert B i T v).out (fun z => zwidth z ≤ layerEntry s) ∧
        Scan (layerInsert B i T v) (layerWords s) 1 := by
    let z : Coeff (r+1) := Fin.snoc v (i:ℤ)
    have zlen : zwidth z ≤ layerEntry s := by
      have eq : zwidth z = zwidth v+i.size+1 := by
        simp [z,zwidth,Fin.sum_univ_castSucc,add_assoc]
      rw [eq]
      have := lw v mem
      dsimp [layerEntry]; omega
    have old : ((slot T (parity z)).map (fun x => zwidth x.1)).getD 0 ≤ layerEntry s := by
      cases e : slot T (parity z) with
      | none => exact Nat.zero_le _
      | some p => exact ok.2 _ _ _ e
    unfold layerInsert
    rw [view_value]
    refine ⟨?_,Scan.charge _ ?_⟩
    · change BoundedTable (if _ then T.setIfInBounds (parity z) (some (z,false)) else T) _
      split <;> first | exact table_write ok _ _ _ zlen | exact ok | split <;> first | exact table_write ok _ _ _ zlen | exact ok
    · change width B+zwidth z+((slot T (parity z)).map (fun x => zwidth x.1)).getD 0 ≤
        enumWords (layerInput s)+s+2*layerEntry s
      omega
  simpa only [Nat.mul_one] using fold_scan L _ _ step A valid

private theorem layers_scan {m r s H} (B : Mat m (r+1)) (h : FullColRank B) (ws : width B ≤ s)
    (V : List (Coeff r)) (hv : Facets (initCols B) V) (cap : layerFuel B ≤ H ∨ LayerCap B H)
    (n i : ℕ) (fuel : i+n ≤ layerFuel B) (A : Table (r+1)) (idx : Indexed A)
    (valid : BoundedTable A (fun z => zwidth z ≤ layerEntry s))
    (prev : ∀ z, (z (Fin.last r)).natAbs < i → Covers B 0 A z) :
    let run := layers B V n i A
    BoundedTable run.out (fun z => zwidth z ≤ layerEntry s) ∧
      Scan run (layerWords s) ((H+1-i+1)*(4^(r+1)*layerSteps s)+1) := by
  let W := layerWords s
  let F := 4^(r+1)*layerSteps s
  have per : 1 ≤ layerSteps s := by dsimp [layerSteps]; omega
  have div : 2^(r+1) ≤ 4^(r+1) := Nat.pow_le_pow_left (by decide) _
  have rle : 4^r ≤ 4^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
  induction n generalizing i A with
  | zero =>
    exact ⟨valid,(Scan.paid A W 1).mono (by omega)⟩
  | succ n ih =>
    let lo := (i:ℚ)^2*gsSq B (Fin.last r)
    let t := (i:ℚ) • col B (Fin.last r)
    let E := enumerate (initCols B) V t
    let add := E.out.foldlM (layerInsert B i) A
    let body : Bool → Run (Table (r+1)) := fun done => if done then pure A else do
      let L ← E
      let T ← L.foldlM (layerInsert B i) A
      layers B V n (i+1) T
    have chk := done_scan B A lo valid (s := W) (by change _ ≤ enumWords (layerInput s)+s+2*layerEntry s; omega)
    change BoundedTable (body (layerDone B A lo).out).out _ ∧ Scan (layerDone B A lo >>= body) _ _
    cases ed : (layerDone B A lo).out with
    | true =>
      have b : Scan (body (layerDone B A lo).out) W 0 := by rw [ed]; exact Scan.pure A W
      refine ⟨valid,(chk.bind b).mono ?_⟩
      have mul := Nat.mul_le_mul div per
      have num : 1 ≤ H+1-i+1 := by omega
      nlinarith [Nat.mul_le_mul_right (4^(r+1)*layerSteps s) num]
    | false =>
      have lim : i ≤ H := by
        rcases cap with c | c
        · omega
        by_contra! high
        have flag := stop_after_cap B h c high A idx prev
        rw [show (layerDone B A ((i:ℚ)^2*gsSq B (Fin.last r))).out = false from ed] at flag
        contradiction
      have bw : width (initCols B) ≤ layerInput s :=
        (init_width B).trans (ws.trans (by dsimp only [layerInput]; omega))
      have en := enumerate_scan (initCols B) (init_fullRank h) V hv t bw (layer_target_width B h ws i (by omega))
      have isz := Nat.size_le.mpr (((show i ≤ layerFuel B by omega).trans (layer_log_bound B h ws)).trans_lt
        (Nat.pow_lt_pow_right (by decide) (show layerLog s<layerLog s+1 by omega)))
      have ins := insert_scan B ws E.out i isz en.2.2 A valid
      obtain ⟨idx',hist⟩ := layer_history_step B h V hv i A idx prev
      have tail := ih (i+1) (by omega) add.out idx' ins.1 hist
      let cost := 4^r*(80*(layerInput s+1))
      have wle : enumWords (layerInput s) ≤ W := by dsimp [W,layerWords]; omega
      have es : Scan E W cost := en.1.widen wle
      have bs := es.bind (f := fun L => do
        let T ← L.foldlM (layerInsert B i) A
        layers B V n (i+1) T) (ins.2.bind (f := fun T => layers B V n (i+1) T) tail.2)
      have bs' : Scan (body (layerDone B A lo).out) W
          (cost+(E.out.length+((H+1-(i+1)+1)*F+1))) := by rw [ed]; exact bs
      refine ⟨tail.1,(chk.bind bs').mono ?_⟩
      have lc : E.out.length ≤ 4^(r+1) := en.2.1.trans ((Nat.pow_le_pow_left (by decide : 2≤4) r).trans rle)
      have op : 2^(r+1)+cost+E.out.length ≤ F := by
        have := Nat.mul_le_mul_right (80*(layerInput s+1)) rle
        change _+4^r*(80*(layerInput s+1))+_ ≤ 4^(r+1)*(80*(layerInput s+1)+10)
        nlinarith
      change 2^(r+1)+(cost+(E.out.length+((H+1-(i+1)+1)*F+1))) ≤ (H+1-i+1)*F+1
      let k := H+1-(i+1)+1
      have eq : H+1-i+1 = k+1 := by dsimp [k]; omega
      calc
        _ = (2^(r+1)+cost+E.out.length)+(k*F+1) := by dsimp only [k]; omega
        _ ≤ F+(k*F+1) := Nat.add_le_add_right op _
        _ = _ := by rw [eq,Nat.add_mul k 1 F]; ring

private theorem representatives_scan {m r s H} (B : Mat m (r+1)) (h : FullColRank B)
    (ws : width B ≤ s) (V : List (Coeff r)) (hv : Facets (initCols B) V) (cap : layerFuel B ≤ H ∨ LayerCap B H) :
    let run := representatives B V
    Scan run (layerWords s) (4^(r+1)*(H+1)*(4*layerSteps s)) ∧ run.out.length ≤ 2^(r+1) ∧
      ∀ z ∈ run.out, zwidth z ≤ layerEntry s := by
  let A : Table (r+1) := Array.replicate (2^(r+1)) none
  have init : Indexed A := indexed_empty (r+1)
  have body := layers_scan B h ws V hv cap (layerFuel B) 0 (by omega) A
    init (table_empty _) (by intros; omega)
  let T := (layers B V (layerFuel B) 0 A).out
  have ret := body.2.bind (f := fun T => (pure (tableValues T) : Run _)) (Scan.pure _ (layerWords s))
  have wb : width B ≤ layerWords s := by dsimp only [layerWords]; omega
  have scan : Scan (representatives B V) (layerWords s) _ :=
    (Scan.paid () _ (4*2^(r+1))).bind ((Scan.charge () wb).bind ret)
  refine ⟨scan.mono ?_,(values_size T).trans body.1.1.le,fun z hz => table_values body.1 z hz⟩
  simp only [Nat.sub_zero,Nat.add_zero]
  have dim : 2^(r+1) ≤ 4^(r+1) := Nat.pow_le_pow_left (by decide) _
  have pos : 1 ≤ 4^(r+1) := Nat.one_le_pow _ _ (by decide)
  have per : 10 ≤ layerSteps s := by dsimp [layerSteps]; omega
  have p1 := Nat.mul_le_mul_left (4^(r+1)) per
  have p2 : 0 ≤ H*(4^(r+1)*layerSteps s) := Nat.zero_le _
  nlinarith

open private block_gs from LinftySVP.Layered.Proofs.C5.Slide
open private run_map from LinftySVP.Layered.Proofs.C5.Voronoi

private def scoreBits {α : Type} [CommSemiring α] (s : α) :=
  let y := productSize (s+1) s (10*(s+layerEntry s+1))
  productSize (s+1) y y

private def rankWords {α : Type} [CommSemiring α] (s : α) :=
  layerWords s + scoreBits s + s + 2*layerEntry s + vectorWidth s (coefficientExponent s (3*s+1))

private theorem single_encoding {m d} (B : Mat m d) (i : Fin m) (j : Fin d) :
    (encRat (B i j)).length ≤ size B := by
  have e := encVec_col_le_size B j
  rw [length_encVec] at e
  exact (Finset.single_le_sum (f := fun i => (encRat (col B j i)).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans e

private theorem score_bits {m d s} (B : Mat m d) (ws : width B ≤ s) (z : Coeff d) (zs : zwidth z ≤ layerEntry s) :
    (score B 0 z).num.natAbs.size + (score B 0 z).den.size ≤ scoreBits s := by
  let Z : Mat d 1 := fun i _ => (z i:ℚ)
  let Y := B*Z
  let G := Y.transpose*Y
  have hm : m ≤ s := by dsimp [width] at ws; omega
  have hd : d ≤ s := by dsimp [width] at ws; omega
  have zz : size Z ≤ 10*(s+layerEntry s+1) := by
    have sum (i : Fin d) : ∑ j, (encRat (Z i j)).length = 2*((z i).natAbs.size+1)+3 := by
      simp [Z,Encoding.encRat_length]
    have dl := Encoding.encNat_length_le_value d
    rw [Encoding.size_eq_sum]
    simp only [sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    dsimp [zwidth] at zs
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.mul_one] at zs
    have one := Encoding.encNat_length_le_value 1
    omega
  have yl : size Y ≤ productSize (s+1) s (10*(s+layerEntry s+1)) :=
    product_size_bound B Z (by omega) (by omega) (by omega) (by (dsimp [width] at ws; omega)) zz
  have gg : size G ≤ scoreBits s := product_size_bound Y.transpose Y (by omega) (by omega)
    (by omega) ((size_transpose Y).le.trans yl) yl
  have sc : G 0 0 = score B 0 z := by
    simp only [score,zero_add,normSq,pow_two]
    rfl
  have en := (single_encoding G 0 0).trans gg
  rw [sc,Encoding.encRat_length] at en
  omega

private theorem key_map_scan {α β} (L : List α) (f : α → Run β) {w}
    (step : ∀ x ∈ L, Scan (f x) w 1) : Scan (L.mapM f) w L.length := by
  have aux (xs : List α) (acc : List β) (ok : ∀ x ∈ xs, Scan (f x) w 1) :
      Scan (List.mapM.loop f xs acc) w xs.length := by
    induction xs generalizing acc with
    | nil => exact Scan.pure _ _
    | cons x xs ih =>
      rw [List.mapM.loop]
      simpa only [List.length_cons,Nat.add_comm 1] using
        (ok x (by simp)).bind (f := fun y => List.mapM.loop f xs (y::acc))
          (ih _ (fun u hu => ok u (List.mem_cons_of_mem _ hu)))
  exact aux L [] step

private def filterStep {m d} (B : Mat m d) (V : List (Coeff d)) : ℚ × Coeff d → Run (List (Coeff d)) := fun (q,z) => do
  if q = 0 then return V
  let ok ← V.foldlM (fun keep v =>
    arithmetic (width B+zwidth z+zwidth v) (keep && decide (q < score B 0 ((2:ℤ) • v-z)))) true
  pure (if ok then z :: V else V)

private theorem filterStep_eval {m d} (B : Mat m d) (V : List (Coeff d)) (p : ℚ × Coeff d) : filterStep B V p = (do
  if p.1 = 0 then return V
  let ok ← V.foldlM (fun keep v =>
    arithmetic (width B+zwidth p.2+zwidth v) (keep && decide (p.1 < score B 0 ((2:ℤ) • v-p.2)))) true
  pure (if ok then p.2 :: V else V)) := by
  obtain ⟨q,z⟩ := p
  rfl

private theorem filter_fold_scan {m d s} (B : Mat m d) (ws : width B ≤ s) (K : List (ℚ × Coeff d))
    (A : List (Coeff d)) (n : ℕ) (room : A.length+K.length ≤ n)
    (small : ∀ p ∈ K, zwidth p.2 ≤ layerEntry s) (old : ∀ v ∈ A, zwidth v ≤ layerEntry s) :
    Scan (K.foldlM (filterStep B) A) (rankWords s) (K.length*n) := by
  induction K generalizing A with
  | nil => simpa only [List.foldlM_nil,List.length_nil,Nat.zero_mul] using Scan.pure A (rankWords s)
  | cons p K ih =>
    have one (v : Coeff d) (mem : v ∈ A) : width B+zwidth p.2+zwidth v ≤ rankWords s := by
      have := old v mem
      have := small p (by simp)
      unfold rankWords; omega
    have step : Scan (filterStep B A p) (rankWords s) n ∧
        (filterStep B A p).out.length ≤ A.length+1 ∧
        ∀ z ∈ (filterStep B A p).out, zwidth z ≤ layerEntry s := by
      rw [filterStep_eval]
      by_cases zero : p.1=0
      · rw [ite_eq_left zero]
        exact ⟨(Scan.pure _ _).mono (by omega),by dsimp [Pure.pure,paid]; omega,old⟩
      rw [ite_eq_right zero]
      let f := fun (keep : Bool) (v : Coeff d) => arithmetic (width B+zwidth p.2+zwidth v)
        (keep && decide (p.1 < score B 0 ((2:ℤ) • v-p.2)))
      have inner := fold_charge A f true (n := 1) (fun v hv _ => Scan.charge _ (one v hv))
      have sc := inner.bind (f := fun b => (pure (if b then p.2::A else A) : Run _))
        (Scan.pure _ _)
      refine ⟨sc.mono (by simp only [List.length_cons] at room; omega),?_⟩
      change (if (A.foldlM f true).out then p.2::A else A).length ≤ _ ∧
        ∀ z ∈ (if (A.foldlM f true).out then p.2::A else A), zwidth z ≤ layerEntry s
      cases e : (A.foldlM f true).out
      · exact ⟨by simp, old⟩
      · refine ⟨le_rfl,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact small p (by simp)
        · exact old _ mem
    have rest := ih _ (by have := step.2.1; simp only [List.length_cons] at room; omega)
      (fun q hq => small q (List.mem_cons_of_mem _ hq)) step.2.2
    rw [List.foldlM_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact step.1.bind rest

private theorem sort_bits (K : List (ℚ × Coeff d)) (a n : ℕ)
    (bounds : ∀ p ∈ K, p.1.num.natAbs.size+p.1.den.size ≤ n) (ha : a ≤ n) :
    K.foldl (fun w p => max w (p.1.num.natAbs.size+p.1.den.size)) a ≤ n := by
  induction K generalizing a with
  | nil => exact ha
  | cons x L ih => exact ih _ (fun y hy => bounds y (List.mem_cons_of_mem x hy)) (max_le ha (bounds _ (by simp)))

private theorem filter_budget {m d s} (B : Mat m d) (ws : width B ≤ s) (L : List (Coeff d))
    (ll : L.length ≤ 2^d) (small : ∀ z ∈ L, zwidth z ≤ layerEntry s) :
    Scan (filterFacets B L) (rankWords s) (20*4^d) := by
  let S := L.flatMap fun z => [z,-z]
  let f := fun z : Coeff d => arithmetic (width B+zwidth z) (score B 0 z,z)
  let K := (S.mapM f).out
  let bits := K.foldl (fun w (p : ℚ × Coeff d) => max w (p.1.num.natAbs.size+p.1.den.size)) 1
  let sorted := K.mergeSort (fun a b => decide (a.1 ≤ b.1))
  let W := rankWords s
  have sb (z) (hz : z ∈ S) : zwidth z ≤ layerEntry s := by
    obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact small _ hv
    · simpa [zwidth] using small _ hv
  have eq : K = S.map (fun v => (score B 0 v,v)) := run_map f S
  have ks (p : ℚ × Coeff d) (hp : p ∈ K) : zwidth p.2 ≤ layerEntry s ∧ p.1 = score B 0 p.2 := by
    rw [eq] at hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact ⟨sb v hv,rfl⟩
  have len : S.length = 2*L.length := by
    dsimp [S]; simp [List.length_flatMap, List.map_const']; omega
  have kl : K.length = S.length := by simp [eq]
  have sl : sorted.length = K.length := List.length_mergeSort ..
  have bw : bits ≤ scoreBits s+1 := sort_bits K 1 _ (fun p hp => by
    have k := ks p hp
    rw [k.2]; exact (score_bits B ws _ k.1).trans (Nat.le_succ _)) (by omega)
  have sp : 1 ≤ s := by dsimp [width] at ws; omega
  have dim : d ≤ s := by dsimp [width] at ws; omega
  have fW : bits+d ≤ W := by dsimp only [W,rankWords,layerWords]; omega
  let count := (K.length+1)*(K.length.size+1)
  have cost : Scan (paid (count*arithmeticFee (bits+d)) ()) W count := by
    refine ⟨?_,Nat.zero_le _⟩
    change count*arithmeticFee (bits+d)+0 ≤ _
    rw [Nat.add_zero]; exact Nat.mul_le_mul_left _ (fee_mono fW)
  have sf := filter_fold_scan B ws sorted [] S.length (by simp [sl,kl]) (fun p hp =>
    (ks p ((List.mergeSort_perm _ _).mem_iff.mp hp)).1) (by simp)
  have mp := key_map_scan S f (w := W) (fun z hz => Scan.charge _ (by
    have := sb z hz; dsimp only [W,rankWords,layerWords]; omega))
  have run : Scan (filterFacets B L) W (S.length+(count+sorted.length*S.length)) := by
    unfold filterFacets
    apply Scan.bind (n := S.length) (k := count+sorted.length*S.length) mp
    apply Scan.bind (n := count) (k := sorted.length*S.length) cost
    exact sf
  apply run.mono
  have kt : K.length.size ≤ K.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have p : 1 ≤ 2^d := Nat.one_le_two_pow
  have len' : S.length ≤ 2*2^d := by rw [len]; omega
  have cc : count ≤ (2*2^d+1)*(2*2^d+1) := Nat.mul_le_mul (by omega) (by omega)
  rw [sl,kl,show (4:ℕ)^d=2^d*2^d by rw [← mul_pow]; rfl]
  nlinarith [Nat.mul_le_mul len' len',Nat.mul_le_mul_left (2^d) p]

private theorem cap_init {m d} (B : Mat m (d+1)) (h : FullColRank B) (H : ℕ) (cap : LayerCap B H) :
    LayerCap (initCols B) H := by
  intro j
  dsimp only
  have first : initCols B = block B 0 d := by rw [block_zero B (Nat.le_succ d)]; rfl
  have cut : block (initCols B) 0 (j.val+1) = block B 0 (j.val+1) := by
    rw [block_zero (initCols B) j.isLt,block_zero B (by omega)]
    rfl
  rw [cut]
  have eq : gsSq (initCols B) j = gsSq B j.castSucc := by
    rw [first]
    exact (block_gs B h (p := 0) (r := d) (by omega) j).trans
      (congrArg (gsSq B) (Fin.ext (by simp)))
  rw [eq]
  exact cap j.castSucc

private def rankSteps {α : Type} [CommSemiring α] (s : α) := 4*layerSteps s+24

private theorem rank_scan {m d s H} (B : Mat m d) (h : FullColRank B) (ws : width B ≤ s)
    (cap : 2^layerLog s ≤ H ∨ LayerCap B H) :
    Scan (rankFacets d B) (rankWords s) (4^d*(H+1)*(d+1)*rankSteps s) := by
  induction d with
  | zero =>
    apply (Scan.paid _ _ 1).mono
    have per : 1 ≤ rankSteps s := by unfold rankSteps; omega
    simp; nlinarith
  | succ d ih =>
    have pref := ih (initCols B) (init_fullRank h) ((init_width B).trans ws)
      (cap.imp_right (cap_init B h H))
    let V := (rankFacets d (initCols B)).out
    have hv : Facets (initCols B) V := rankFacets_correct _ (init_fullRank h)
    have rep := representatives_scan B h ws V hv (cap.imp_left (fun le => (layer_log_bound B h ws).trans le))
    let L := (representatives B V).out
    have wide : layerWords s ≤ rankWords s := by unfold rankWords; omega
    have r := pref.bind (f := fun V => do
      let L ← representatives B V
      filterFacets B L) ((rep.1.widen wide).bind (filter_budget B ws L rep.2.1 rep.2.2))
    apply r.mono
    have pw : 4^d ≤ 4^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    change _ + (4^(d+1)*(H+1)*(4*layerSteps s)+20*4^(d+1)) ≤ _
    calc
      _ ≤ 4^(d+1)*(H+1)*(d+1)*rankSteps s + (4^(d+1)*(H+1)*(4*layerSteps s)+20*4^(d+1)) := by gcongr
      _ ≤ _ := by
        let e := 4^(d+1)
        change e*(H+1)*(d+1)*(4*layerSteps s+24)+(e*(H+1)*(4*layerSteps s)+20*e) ≤ e*(H+1)*(d+1+1)*(4*layerSteps s+24)
        nlinarith only [Nat.zero_le (e*H),Nat.zero_le e]

private theorem pick_scan {m d s} (B : Mat m d) (h : FullColRank B) (ws : width B ≤ s) (V : List (Coeff d))
    (hv : Facets B V) :
    Scan (pick B V) (rankWords s) V.length ∧ zwidth (pick B V).out ≤ vectorWidth s (coefficientExponent s (3*s+1)) := by
  let K := vectorWidth s (coefficientExponent s (3*s+1))
  have small (z) (hz : z ∈ V) : zwidth z ≤ K := coefficient_width B h ws z
    ((facet_norm B ws z ((hv.2 _).mp hz)).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  let f := fun (a : Option (ℚ × Coeff d)) (z : Coeff d) =>
    let q := score B 0 z
    arithmetic (width B+zwidth z) (match a with
      | none => some (q,z)
      | some (p,_) => if q < p then some (q,z) else a)
  let P := fun (a : Option (ℚ × Coeff d)) => ∀ p ∈ a, zwidth p.2 ≤ K
  have scan := fold_scan V f P (w := rankWords s) (n := 1) (fun z hz a ha => by
    have zw := small z hz
    refine ⟨?_, Scan.charge _ (by change _ ≤ layerWords s+scoreBits s+s+2*layerEntry s+K; omega)⟩
    cases a with
    | none => simpa [f,P,arithmetic] using zw
    | some p =>
      by_cases lt : score B 0 z < p.1
      · simpa [f,P,arithmetic,lt] using zw
      · simpa [f,P,arithmetic,lt] using ha) none (by simp [P])
  have ret := scan.2.bind (f := fun b => (pure ((b.map Prod.snd).getD 0) : Run _)) (Scan.pure _ _)
  rw [Nat.mul_one,Nat.add_zero] at ret
  refine ⟨ret,?_⟩
  change zwidth (((V.foldlM f none).out.map Prod.snd).getD 0) ≤ K
  cases e : (V.foldlM f none).out with
  | none =>
    apply digits_width _ (by unfold width at ws; omega)
    simp
  | some p => exact scan.1 p (by rw [e]; simp)

private def preparedSteps {α : Type} [CommSemiring α] (s : α) := (s+1)*rankSteps s+2

private theorem prepared_scan {m d s H} (B : Mat m d) (h : FullColRank B) (ws : width B ≤ s)
    (cap : 2^layerLog s ≤ H ∨ LayerCap B H) :
    Scan (svpPrepared B) (rankWords s) (4^d*(H+1)*preparedSteps s) ∧
    zwidth (svpPrepared B).out ≤ vectorWidth s (coefficientExponent s (3*s+1)) := by
  have r := rank_scan B h ws cap
  have f := rankFacets_correct B h
  have pick := pick_scan B h ws _ f
  refine ⟨(r.bind pick.1).mono ?_,pick.2⟩
  have cnt := facet_count h f
  have le : 2^d ≤ 4^d := Nat.pow_le_pow_left (by decide) d
  have dim : d ≤ s := by unfold width at ws; omega
  have bound := Nat.mul_le_mul_left (4^d*(H+1)) (Nat.mul_le_mul_right (rankSteps s) (Nat.add_le_add_right dim 1))
  unfold preparedSteps
  have small : (rankFacets d B).out.length ≤ 2*4^d := by omega
  nlinarith [Nat.zero_le (4^d*H)]

/-- MV13 §2 (bit convention), §§4–5, GDD26 App. A.4. Scanned coefficients,
target scalings and squared lengths have polynomial encodings even before
the layer cap estimate. Input dimensions include rectangular ambient rows. -/
theorem voronoi_bits : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), FullColRank B →
    (svpPrepared B).peak + zwidth (svpPrepared B).out ≤ C * (width B)^e := by
  let s := (Polynomial.X : Polynomial ℕ)
  let p := rankWords s+vectorWidth s (coefficientExponent s (3*s+1))
  obtain ⟨C,k,poly⟩ := polynomial_growth p
  refine ⟨C,k,?_⟩
  intro m d B h
  let x := width B
  have run := prepared_scan B h le_rfl (H := 2^layerLog x) (Or.inl le_rfl)
  have e := poly ⟨x,by dsimp [x,width]; omega⟩
  simp only [p,s,rankWords,scoreBits,layerWords,layerEntry,layerInput,layerLog,enumWidth,enumWords,
    walkWords,residualWidth,vectorWidth,coefficientExponent,coordinateSize,productSize,inverseSize,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,
    Polynomial.eval_X] at e
  exact (Nat.add_le_add run.1.peak run.2).trans e

/-- MV13 Thm. 5.4, sum of rank costs, including stable sorting, sign filter and pick. -/
theorem prepared_work : ∃ C e : ℕ, ∀ {m d} (B : Mat m d) (H : ℕ), FullColRank B →
    LayerCap B H → (svpPrepared B).work ≤ C * 4^d * (H+1) * (width B)^e := by
  let s := (Polynomial.X : Polynomial ℕ)
  let p := preparedSteps s*feePolynomial (rankWords s)
  obtain ⟨C,k,poly⟩ := polynomial_growth p
  refine ⟨C,k,?_⟩
  intro m d B H h cap
  let x := width B
  have run := (prepared_scan B h le_rfl (Or.inr cap)).1.work
  have e := poly ⟨x,by dsimp [x,width]; omega⟩
  simp only [p,s,preparedSteps,rankSteps,layerSteps,rankWords,scoreBits,layerWords,layerEntry,layerInput,
    layerLog,enumWidth,enumWords,walkWords,residualWidth,vectorWidth,coefficientExponent,coordinateSize,
    productSize,inverseSize,feePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X] at e
  change preparedSteps x*arithmeticFee (rankWords x) ≤ C*x^k at e
  calc
    _ ≤ 4^d*(H+1)*preparedSteps x*arithmeticFee (rankWords x) := run
    _ ≤ 4^d*(H+1)*(C*x^k) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ e
    _ = _ := by ring

open private parity_radius gs_real from LinftySVP.Layered.Proofs.C5.Voronoi
open private block_gs gs_positive from LinftySVP.Layered.Proofs.C5.Slide

private theorem lovasz_of_none {m d} (B : Mat m d) (hn : badPair B = none)
    (i j : Fin d) (adj : j.val = i.val + 1) :
    3/4 * gsSq B i ≤ gsSq B j + (col B j ⬝ᵥ rationalGS B i)^2 / gsSq B i := by
  have mem : j ∈ List.finRange d := by simp
  unfold badPair at hn
  generalize List.finRange d = xs at hn mem
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rw [List.forIn_cons] at hn
    rcases List.mem_cons.mp mem with rfl | mem
    · have ha : 0 < j.val := by omega
      have eq : (⟨j.val-1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
      simp only [ite_eq_left ha,eq,gt_iff_lt] at hn
      by_contra! lt
      rw [ite_eq_left lt] at hn
      contradiction
    · by_cases ha : 0 < a.val
      · simp only [ite_eq_left ha,gt_iff_lt] at hn
        split at hn
        · contradiction
        · exact ih hn mem
      · simp only [ite_eq_right ha] at hn
        exact ih hn mem

private theorem lll_guarantee {m d} (B : Mat m d) (h : FullColRank B) :
    Literature.LLLGuarantee (applyChange B (lll B).out) := by
  let A := applyChange B (lll B).out
  obtain ⟨stop,sz⟩ := lll_stops B h
  refine ⟨sz,?_⟩
  intro i j adj
  let t := col A j ⬝ᵥ rationalGS A i
  have lov := lovasz_of_none A stop i j adj
  have small : 2 * |t| ≤ gsSq A i := by
    have e := sz i j (show i < j from (show i.val < j.val by omega))
    change 2 * |inner ℝ (toE (col A j)) (gs A i)| ≤ ‖gs A i‖^2 at e
    rw [← gs_real,← rationalGS_spec A i, A4Math.inner_toE] at e
    exact_mod_cast e
  have hp : 0 < gsSq A i := by
    exact gs_positive A (fullColRank_mul_intMatrix B h _ (lll_unit B)) i
  have bound : t^2 / gsSq A i ≤ gsSq A i / 4 := by
    apply (div_le_iff₀ hp).mpr
    have sq := mul_self_le_mul_self (show 0 ≤ 2*|t| by positivity) small
    nlinarith [sq_abs t]
  change 3/4 * gsSq A i ≤ gsSq A j + t^2 / gsSq A i at lov
  rw [← gs_real,← gs_real]
  exact_mod_cast (by linarith)

/-- MV13 Lem. 4.6, nearest-plane rounding on 2L and the LLL GS chain. -/
theorem basic_height {m d} (B : Mat m d) (h : FullColRank B) :
    LayerCap (applyChange B (lll B).out) (2^((d+1)/2)*(d+1)) := by
  let A := applyChange B (lll B).out
  have rank : FullColRank A := fullColRank_mul_intMatrix B h _ (lll_unit B)
  intro j
  dsimp only
  intro z
  let P := block A 0 (j.val+1)
  obtain ⟨w,par,rad⟩ := parity_radius P z
  refine ⟨w,par,?_⟩
  have each (i : Fin (j.val+1)) : gsSq P i ≤ (2 : ℚ)^d * gsSq A j := by
    let t : Fin d := ⟨i.val,by omega⟩
    have ht : t ≤ j := by change i.val ≤ j.val; omega
    have chain := lll_squared_chain (lll_guarantee B h) t j ht
    have pw : (2 : ℝ)^(j.val-t.val) ≤ 2^d := pow_le_pow_right₀ (by norm_num) (by omega)
    have e := chain.trans (mul_le_mul_of_nonneg_right pw (sq_nonneg _))
    rw [← gs_real,← gs_real] at e
    rw [show gsSq P i = gsSq A t from by
      simpa only [Nat.zero_add] using block_gs A rank (p := 0) (r := j.val+1) (by omega) i]
    exact_mod_cast e
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have raw : normSq (position P w) ≤ (j.val+1 : ℕ) * (2^d * gsSq A j) := by
    simpa only [score,zero_add] using rad.trans sum
  have dim : ((j.val+1 : ℕ) : ℚ) ≤ d+1 := by exact_mod_cast (by omega : j.val+1 ≤ d+1)
  have power : (2:ℚ)^d ≤ (2^((d+1)/2))^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have g : 0 ≤ gsSq A j := (gs_positive A rank j).le
  push_cast
  apply raw.trans
  calc
    _ ≤ ((d:ℚ)+1) * ((2^((d+1)/2):ℚ)^2 * gsSq A j) := by gcongr
    _ ≤ (2^((d+1)/2)*((d:ℚ)+1))^2 * gsSq A j := by
      rw [mul_pow]
      have fac : (d:ℚ)+1 ≤ ((d:ℚ)+1)^2 := by nlinarith [sq_nonneg (d:ℚ)]
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left fac (sq_nonneg ((2:ℚ)^((d+1)/2)) )) g]

/-- MV13 Alg. 3, exact charge decomposition for the final multiplication,
including both the preparer's nested calls and the Voronoi run. -/
theorem mapped_work_eq {m d} (B : Mat m d) (p : Run (Change d)) :
    let T := applyChange B p.out
    (mappedSVP B p).work = p.work + (svpPrepared T).work +
      arithmeticFee (width B + width T + width (intMatrixRat p.out) + zwidth (svpPrepared T).out) := by
  let fee := fun T : Mat m d => p.work + (svpPrepared T).work +
    arithmeticFee (width B + width T + width (intMatrixRat p.out) + zwidth (svpPrepared T).out)
  calc
    _ = fee (matrixView (applyChange B p.out)).read := by
      simp [fee,mappedSVP,Run.work,Bind.bind,Pure.pure,arithmetic,paid,List.sum_append]
      omega
    _ = _ := congrArg fee (matrixView_read (applyChange B p.out))

/-- MV13 Thm. 5.4, polynomial substitution at preparation and coefficient
readback. Used for both the base solver and the conditioned solver. -/
theorem mapped_budget (pre : {m d : ℕ} → Mat m d → Run (Change d)) (H : ℕ → ℕ)
    (base : ℕ) (hb : 1 ≤ base)
    (unit : ∀ {m d} (B : Mat m d), FullColRank B → IsUnit (pre B).out.det)
    (cap : ∀ {m d} (B : Mat m d), 0 < d → FullColRank B → LayerCap (applyChange B (pre B).out) (H d))
    (slope : ∃ F h : ℕ, ∀ d, 4^d*(H d+1) ≤ F*base^d*(d+1)^h)
    (setup : ∃ P p : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
      (pre B).work ≤ P*base^d*(width B)^p)
    (lengths : ∃ L l : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
      width (intMatrixRat (pre B).out) + width (applyChange B (pre B).out) ≤ L*(width B)^l) :
    KernelBound (fun B => mappedSVP B (pre B)) base := by
  obtain ⟨F,h,exp⟩ := slope
  obtain ⟨P,p,sp⟩ := setup
  obtain ⟨L,l,len⟩ := lengths
  obtain ⟨V,v,vor⟩ := prepared_work
  obtain ⟨Z,z,bits⟩ := voronoi_bits
  let X : {u : ℕ // 1 ≤ u} → ℕ := Subtype.val
  have pos : ∀ a, 1 ≤ X a := fun a => a.2
  let c := fun n => Poly.constant (X := X) n
  let x := (Poly.argument : Poly X X)
  let y := (c L).mul (x.pow l)
  have charge := (c 64).mul
    (((((x.add pos y).add pos y).add pos ((c Z).mul (y.pow z))).add pos (c 2)).pow 8)
  have setupPoly := (c P).mul (x.pow p)
  obtain ⟨C,k,poly⟩ := (setupPoly.add pos (((c (V*F)).mul (x.pow h)).mul (y.pow v))).add pos charge
  refine ⟨C,k,?_⟩
  intro m d B hd full
  let u := width B
  let T := applyChange B (pre B).out
  have ht : FullColRank T := by
    exact fullColRank_mul_intMatrix _ full _ (unit B full)
  have dim : d+1 ≤ u := by dsimp [u,width]; omega
  have sz := len B hd full
  have st : width T ≤ L*u^l := (Nat.le_add_left _ _).trans sz
  have su : width (intMatrixRat (pre B).out) ≤ L*u^l := (Nat.le_add_right _ _).trans sz
  have coeff := (Nat.le_add_left _ _).trans (bits T ht)
  have zbound : zwidth (svpPrepared T).out ≤ Z*(L*u^l)^z :=
    coeff.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left st _))
  have vc : (svpPrepared T).work ≤ base^d*(V*F*u^h*(L*u^l)^v) := by
    calc
      _ ≤ V*4^d*(H d+1)*(width T)^v := vor T _ ht (cap _ hd full)
      _ = V*(4^d*(H d+1))*(width T)^v := by ring
      _ ≤ V*(F*base^d*u^h)*(L*u^l)^v := Nat.mul_le_mul (Nat.mul_le_mul_left _
        ((exp d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim _)))) (Nat.pow_le_pow_left st _)
      _ = _ := by ring
  have f : arithmeticFee (u + width T + width (intMatrixRat (pre B).out) + zwidth (svpPrepared T).out) ≤
      base^d * arithmeticFee (u + L*u^l + L*u^l + Z*(L*u^l)^z) := by
    apply le_trans ?_ (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < base) d))
    unfold arithmeticFee
    gcongr
  rw [mapped_work_eq]
  have a := Nat.add_le_add (Nat.add_le_add (sp B hd full) vc) f
  apply a.trans
  calc
    _ = base^d*(P*u^p + V*F*u^h*(L*u^l)^v + arithmeticFee (u+L*u^l+L*u^l+Z*(L*u^l)^z)) := by
      dsimp [u]; ring
    _ ≤ base^d*(C*u^k) := Nat.mul_le_mul_left _ (poly ⟨u,(by (dsimp [u,width]; omega))⟩)
    _ = _ := by ring

/-- MV13 Cor. 4.11 with optimized VEnum at the base level. 8^d suffices
at half rank. It is never charged at the outer two-thirds rank. -/
theorem basic_work : KernelBound basicMV 8 := by
  obtain ⟨A,p,bound⟩ := lll_bits_work
  apply mapped_budget (fun B => lll B) (fun d => 2^((d+1)/2)*(d+1)) 8 (by decide)
    (fun B _ => lll_unit B) (fun B _ h => basic_height B h)
  · refine ⟨2,1,fun d => ?_⟩
    have hh : 2^((d+1)/2) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    have one : 1 ≤ 2^d*(d+1) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    calc
      _ ≤ 4^d*(2^d*(d+1)+2^d*(d+1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hh) one)
      _ = _ := by rw [show (8:ℕ)^d = 4^d*2^d by rw [← mul_pow]; rfl]; ring
  · refine ⟨A,p,fun B _ h => ?_⟩
    have b := bound B h
    exact (by omega : (lll B).work ≤ A*(width B)^p).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 8) _)))
  · exact ⟨A,p,fun B _ h => by have b := bound B h; omega⟩

open LinftySVP.Layered.Proofs.Banaszczyk
open private ArithmeticProof.gs_in_range from LinftySVP.Layered.Proofs.C5.Arithmetic
open private rev_rank lambda_le_member rev_head_sq from LinftySVP.Layered.Proofs.C5.Slide
open private position_injective from LinftySVP.Layered.Proofs.C5.Voronoi

private theorem lambda_reverseDual {m r} (P : Mat m r) :
    lambda1 (reverseDual P) = lambda1 (dual P) := by
  have eq (z : Coeff r) : position (reverseDual P) z = position (dual P) (z ∘ Fin.rev) := by
    funext i
    change ∑ j, reverseDual P i j * (z j : ℚ) = ∑ j, dual P i j * (z j.rev : ℚ)
    simp only [reverseDual,tabulate_eq]
    simpa using Equiv.sum_comp Fin.revPerm (fun j => dual P i j * (z j.rev : ℚ))
  have lat : FasterSVP.GDD26.lattice (reverseDual P) = FasterSVP.GDD26.lattice (dual P) := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z ∘ Fin.rev,(eq z).symm⟩
    · rintro ⟨z,rfl⟩
      refine ⟨z ∘ Fin.rev,?_⟩
      change position (reverseDual P) (z ∘ Fin.rev) = position (dual P) z
      simpa [Function.comp_def] using eq (z ∘ Fin.rev)
  simp only [lambda1,lat]

/-- The two Gaussian tail estimates apply to each coefficient shift in the unit cube. -/
private theorem parity_shift_hit {n : ℕ} (B : RationalBasis n) (hn : 2 ≤ n) (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hgap : ∀ k ≠ 0, (3/4 : ℝ) * n ≤ (radius (Analysis.dualBasis B) 0 k / s⁻¹) ^ 2)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) : ∃ z, (radius B x z / s) ^ 2 < (1/3 : ℝ) * n := by
  classical
  let D := Analysis.dualBasis B
  let F := s ^ n / covolume B
  let q := 2 * Real.exp (-Real.pi * (3/4) * (1 - (2 : ℝ)⁻¹ ^ 2))
  let p := (4/3) * Real.exp (-Real.pi * (1/3) * (1 - (4/3 : ℝ)⁻¹ ^ 2))
  have hF : 0 ≤ F := div_nonneg (pow_nonneg hs.le _) (covolume_nonneg _)
  have hq : tail D s⁻¹ 0 (3/4) ≤ q ^ n * mass D s⁻¹ 0 :=
    gaussian_tail D (Analysis.dualBasis_det_ne_zero hB) (inv_pos.mpr hs) (a := 2) (by norm_num) 0
      (fun _ => ⟨le_rfl, zero_lt_one⟩) (3/4)
  have hdiff : mass B s 0 - mass B s x ≤ 2 * q ^ n * mass B s 0 := by
    calc
      _ ≤ F * (2 * tail D s⁻¹ 0 (3/4)) := mass_deficit B hB hs x hx hgap
      _ ≤ F * (2 * (q ^ n * mass D s⁻¹ 0)) := by gcongr
      _ = _ := by rw [mass_origin_dual B hB hs]; dsimp only [D, F]; ring
  have hp := gaussian_tail B hB hs (a := 4/3) (by norm_num) x hx (1/3)
  by_contra! hmiss
  have hfull : tail B s x (1/3) = mass B s x := by
    unfold tail mass
    exact tsum_congr fun z => ite_eq_left (hmiss z)
  rw [hfull] at hp
  change mass B s x ≤ p ^ n * mass B s 0 at hp
  have hm : 0 < mass B s 0 := by
    have he := (summable_term B hB hs 0).le_tsum (0 : Fin n → ℤ)
      (fun z _ => (show 0 ≤ term B s 0 z from (Real.exp_pos _).le))
    exact zero_lt_one.trans_le ((term_origin B s) ▸ he)
  have hsmall : (2 * q ^ n + p ^ n) * mass B s 0 < 1 * mass B s 0 :=
    mul_lt_mul_of_pos_right (two_tail_budget hn) hm
  linarith only [hdiff, hp, hsmall]

private theorem square_parity {d} (B : RationalBasis d) (hd : 2 ≤ d) (h : B.det ≠ 0) (v : Coeff d) :
    ∃ u, parity u = parity v ∧ FasterSVP.GDD26.norm (position B u)*lambda1 (Analysis.dualBasis B) ≤ d := by
  let D := Analysis.dualBasis B
  let a := lambda1 D
  have hp : 0 < a := lambda1_pos D (by omega) (Analysis.dualBasis_det_ne_zero h)
  obtain ⟨s,hs,eq⟩ := matching_width (n := d) (by omega) hp
  let x := fun i => ((v i % 2 : ℤ) : ℝ)/2
  have hx (i : Fin d) : x i ∈ Set.Ico 0 1 := by
    have z : v i % 2 = 0 ∨ v i % 2 = 1 := by omega
    rcases z with z | z <;> norm_num [x,z]
  have gap (k : Coeff d) (nz : k ≠ 0) : (3/4:ℝ)*d ≤ (radius D 0 k/s⁻¹)^2 := by
    rw [← eq,div_inv_eq_mul,mul_pow,mul_comm (s^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le
      (lambda1_le_radius D (Analysis.dualBasis_det_ne_zero h) nz) 2) (sq_nonneg _)
  obtain ⟨z,hz⟩ := parity_shift_hit B hd h hs gap x hx
  let u : Coeff d := fun i => 2*z i + v i % 2
  refine ⟨u,?_,?_⟩
  · unfold parity
    apply Finset.sum_congr rfl
    intro i _
    rw [show u i%2=v i%2 by dsimp [u]; omega]
  have coeff : (fun i => ((u i : ℤ):ℝ) + (0 : Fin d → ℝ) i) =
      (2:ℝ) • (fun i => (z i:ℝ)+x i) := by
    funext i
    simp [u,x]
    ring
  have len : FasterSVP.GDD26.norm (position B u) = 2*radius B x z := by
    change FasterSVP.GDD26.norm (latticeMap B u) = _
    rw [← radius_zero_shift,radius,coeff]
    simp [radius,physical,Matrix.mulVec_smul,_root_.norm_smul]
  rw [len]
  rw [div_pow,div_lt_iff₀ (sq_pos_of_pos hs)] at hz
  change 2 * radius B x z * a ≤ d
  apply (sq_le_sq₀ (by exact mul_nonneg (mul_nonneg (by norm_num) (_root_.norm_nonneg _)) hp.le)
    (Nat.cast_nonneg d)).mp
  calc
    _ = 4*(radius B x z)^2*a^2 := by ring
    _ ≤ 4*((1/3:ℝ)*d*s^2)*a^2 := by gcongr
    _ = _ := by linear_combination (4/3*(d:ℝ))*eq

/-- Rational coordinates in the intrinsic span. Independently rescaling the GS columns
makes their squared lengths lie between one and four. -/
private theorem rational_frame {m d} (B : Mat m d) (h : FullColRank B) :
    ∃ (H : Mat m d) (R : Mat d d) (w : Fin d → ℚ), B = H*R ∧ IsUnit R.det ∧
      H.transpose*H = Matrix.diagonal w ∧ ∀ i, 1 ≤ w i ∧ w i ≤ 4 := by
  let g := rationalGS B
  have pos (i : Fin d) : (0:ℝ) < gsSq B i := by exact_mod_cast gs_positive B h i
  have chooseScale (i : Fin d) : ∃ s : ℚ, 0 < s ∧ s^2 ≤ gsSq B i ∧ gsSq B i ≤ 4*s^2 := by
    let b := Real.sqrt (gsSq B i : ℝ)
    have bp : 0 < b := Real.sqrt_pos.mpr (pos i)
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (show b/2 < b by linarith)
    have sn : (0:ℝ) < s := by linarith
    have sq : b^2 = (gsSq B i : ℝ) := Real.sq_sqrt (pos i).le
    refine ⟨s,by exact_mod_cast sn,?_,?_⟩
    · exact_mod_cast ((pow_le_pow_left₀ sn.le hs'.le 2).trans_eq sq)
    · have e := pow_le_pow_left₀ bp.le (show b ≤ 2*(s:ℝ) by linarith) 2
      rw [sq] at e
      exact_mod_cast (show (gsSq B i:ℝ) ≤ 4*(s:ℝ)^2 by nlinarith)
  choose s hp hlo hhi using chooseScale
  let H : Mat m d := fun i j => g j i/(s j)
  let w := fun i => gsSq B i/(s i)^2
  have lo (i : Fin d) : 1 ≤ w i := (le_div_iff₀ (sq_pos_of_pos (hp i))).mpr (by simpa using hlo i)
  have gram : H.transpose*H = Matrix.diagonal w := by
    ext i j
    change ∑ t, (g i t/s i)*(g j t/s j) = _
    simp_rw [div_mul_div_comm,← Finset.sum_div]
    by_cases e : i=j
    · subst j
      simp [w,gsSq,normSq,g,pow_two]
    · rw [Matrix.diagonal_apply_ne _ e,div_eq_zero_iff]
      left
      change g i ⬝ᵥ g j = 0
      apply Rat.cast_injective (α := ℝ)
      rw [← A4Math.inner_toE,show toE (g i) = gs B i from rationalGS_spec _ _,
        show toE (g j) = gs B j from rationalGS_spec _ _,Rat.cast_zero]
      exact InnerProductSpace.gramSchmidt_orthogonal ℝ _ e
  choose c hc using ArithmeticProof.gs_in_range B
  let Q : Mat d d := fun i j => c j i/s j
  have columns : H = B*Q := by
    ext i j
    change g j i/s j = ∑ k, B i k*(c j k/s j)
    simp_rw [mul_div_assoc',← Finset.sum_div]
    exact congrArg (fun t : ℚ => t/s j) (congrFun (hc j) i).symm
  have qUnit : IsUnit Q.det := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have nz : (H.transpose*H).det ≠ 0 := by
      rw [gram,Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (lt_of_lt_of_le zero_lt_one (lo j)).ne'
    apply nz
    rw [columns,Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.det_mul,zero,mul_zero]
  refine ⟨H,Q⁻¹,w,?_,Matrix.isUnit_nonsing_inv_det Q qUnit,gram,fun i => ⟨lo i,?_⟩⟩
  · rw [columns,Matrix.mul_assoc,Matrix.mul_nonsing_inv Q qUnit,Matrix.mul_one]
  · exact (div_le_iff₀ (sq_pos_of_pos (hp i))).mpr (hhi i)

private theorem frame_square {m d} (H : Mat m d) {w : Fin d → ℚ}
    (gram : H.transpose*H = Matrix.diagonal w) (v : Point d) :
    normSq (H.mulVec v) = ∑ i, w i*(v i)^2 := by
  change ∑ i, (H.mulVec v i)^2 = _
  simp only [pow_two]
  change H.mulVec v ⬝ᵥ H.mulVec v = _
  have e : H.mulVec v ⬝ᵥ H.mulVec v = v ⬝ᵥ (H.transpose*H).mulVec v := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec v,Matrix.vecMul_transpose]
  rw [e,gram]
  simp [Matrix.mulVec_diagonal,dotProduct,mul_left_comm]

private theorem frame_dual_norm {m d} (B H : Mat m d) (R : Mat d d) (hb : FullColRank B)
    (eq : B = H*R) (unit : IsUnit R.det) {w : Fin d → ℚ} (gram : H.transpose*H = Matrix.diagonal w)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 4) (z : Coeff d) :
    FasterSVP.GDD26.norm (position (dual B) z) ≤ FasterSVP.GDD26.norm (position (Analysis.dualBasis R) z) := by
  let E := Matrix.diagonal w
  let F := Matrix.diagonal fun i => (w i)⁻¹
  have ef : F*E = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [(fun i => inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (hw i).1).ne')]
  have inv : E⁻¹ = F := Matrix.inv_eq_left_inv ef
  have df : dual B = H*F*R⁻¹.transpose := by
    rw [dual_formula B hb,eq,Matrix.transpose_mul,← Matrix.mul_assoc (R.transpose*H.transpose),
      Matrix.mul_assoc R.transpose H.transpose,gram,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      ← Matrix.transpose_nonsing_inv]
    change H*R*(R⁻¹*(E⁻¹*R⁻¹.transpose)) = _
    simp only [← Matrix.mul_assoc,Matrix.mul_assoc H R R⁻¹,Matrix.mul_nonsing_inv R unit,Matrix.mul_one,inv]
  have gr : (H*F).transpose*(H*F) = F := by
    rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc F.transpose H.transpose,gram]
    change F.transpose*E*F = F
    rw [show F.transpose = F from Matrix.diagonal_transpose _,ef,Matrix.one_mul]
  rw [df]
  unfold position Analysis.dualBasis
  rw [← Matrix.mulVec_mulVec]
  apply Real.sqrt_le_sqrt
  apply Rat.cast_le.mpr
  rw [frame_square _ gr]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (hw i).1)

/-- MV13 Lem. 2.1, Banaszczyk (1993) Thm. 2.1. Apply last-minimum transference to
the intrinsic dual and round in a sublattice of independent short columns. -/
theorem dual_parity_radius {m d} (B : Mat m d) (hd : 0 < d) (h : FullColRank B) (z : Coeff d) :
    ∃ u, parity u = parity z ∧
      FasterSVP.GDD26.norm (position B u) * lambda1 (dual B) ≤ (d : ℝ)^2 := by
  by_cases one : d=1
  · subst d
    obtain ⟨u,par,rad⟩ := parity_radius B z
    refine ⟨u,par,?_⟩
    let D := reverseDual B
    have rank := rev_rank B h
    have du := lambda_le_member D (A4Math.col_mem_lattice D (0 : Fin 1)) (rank.ne_zero _)
    have dlen : FasterSVP.GDD26.norm (col D 0) = (Real.sqrt (gsSq B 0 : ℝ))⁻¹ := by
      unfold FasterSVP.GDD26.norm
      rw [rev_head_sq (r := 0) B h,Rat.cast_inv,Real.sqrt_inv]
      rfl
    have dp : 0 < Real.sqrt (gsSq B 0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast gs_positive B h 0)
    have ub : FasterSVP.GDD26.norm (position B u) ≤ Real.sqrt (gsSq B 0 : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by simpa [score] using rad))
    rw [← lambda_reverseDual B]
    simpa [dp.ne'] using mul_le_mul ub (du.trans_eq dlen) (lambda1_nonneg _) dp.le
  obtain ⟨H,R,w,eq,unit,gram,hw⟩ := rational_frame B h
  obtain ⟨u,par,ub⟩ := square_parity R (by omega) unit.ne_zero z
  refine ⟨u,par,?_⟩
  have pl : FasterSVP.GDD26.norm (position B u) ≤ 2*FasterSVP.GDD26.norm (position R u) := by
    rw [eq]
    change Real.sqrt (normSq ((H*R).mulVec _) : ℝ) ≤ _
    rw [← Matrix.mulVec_mulVec,frame_square H gram]
    let v := position R u
    have le : (∑ i, w i*(v i)^2) ≤ 4*normSq v := by
      rw [normSq,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg _)
    change Real.sqrt (↑(∑ i, w i*v i^2 : ℚ)) ≤ 2*Real.sqrt (normSq v : ℝ)
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num] using Real.sqrt_le_sqrt (Rat.cast_le (K := ℝ) |>.mpr le)
  have dl : lambda1 (dual B) ≤ lambda1 (Analysis.dualBasis R) := by
    let S := Analysis.dualBasis R
    have sr : FullColRank S := Matrix.linearIndependent_cols_of_det_ne_zero (Analysis.dualBasis_det_ne_zero unit.ne_zero)
    obtain ⟨y,sy⟩ := A4Math.exists_isShortest S hd sr
    obtain ⟨v,hv⟩ := sy.1
    have vn : v ≠ 0 := by
      intro e
      apply sy.2.1
      rw [← hv,e]
      exact Matrix.mulVec_zero _
    have br : FullColRank (dual B) := by
      rw [dual_formula B h]
      apply Matrix.mulVec_injective_iff.mp
      intro x y he
      change (B*(B.transpose*B)⁻¹).mulVec x = (B*(B.transpose*B)⁻¹).mulVec y at he
      simp only [← Matrix.mulVec_mulVec] at he
      exact Matrix.mulVec_injective_of_det_ne_zero (Matrix.isUnit_nonsing_inv_det _
        (A4.gram_isUnit B h)).ne_zero (Matrix.mulVec_injective_iff.mpr h he)
    have nz : position (dual B) v ≠ 0 := by
      intro zero
      apply vn
      apply position_injective br
      exact zero.trans (Matrix.mulVec_zero _).symm
    have e := (lambda_le_member (dual B) ⟨v,rfl⟩ nz).trans (frame_dual_norm B H R h eq unit gram hw v)
    change position S v = y at hv
    rw [show Analysis.dualBasis R = S from rfl,hv,A4Math.isShortest_norm_eq_lambda1 sy] at e
    exact e
  have le := mul_le_mul pl dl (lambda1_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have dim : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  exact le.trans (by nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (sub_nonneg.mpr dim)])

open private matRead gs_block_last leading Keeps keeps_trans keeps_gs tidy_keeps embed_keeps change_combine
  block_zero leading_rank tidy_unit combine_unit embed_unit install_unit_all block_embed
  rev_rank rev_head_norm sqrt_gs lll_last_at fold_out_eq from LinftySVP.Layered.Proofs.C5.Slide
open private ArithmeticProof.dual_change ArithmeticProof.cast_inverse from LinftySVP.Layered.Proofs.C5.Arithmetic

private theorem prefix_dual_kept {m d r} {B C : Mat m d} (h : FullColRank B)
    (hr : r ≤ d) (keep : Keeps B C r hr) :
    lambda1 (dual (block C 0 r)) = lambda1 (dual (block B 0 r)) := by
  obtain ⟨U,hu,e⟩ := keep
  rw [block_zero C hr,block_zero B hr,e,ArithmeticProof.dual_change _ (leading_rank B h r hr) _ hu,
    ← ArithmeticProof.cast_inverse U hu]
  change lambda1 (_ * intMatrixRat U⁻¹.transpose) = _
  have un := Matrix.isUnit_det_transpose _ (Matrix.isUnit_nonsing_inv_det U hu)
  have lat := sameLattice_mul_intMatrix (dual (leading B r hr)) _ un
  unfold SameLattice at lat
  unfold lambda1
  rw [lat]

private def prefixAnswer {m r} (D : Mat m r) : Coeff r :=
  (if r < 4 then query basicMV D else shortVia basicMV D (half r)).out

private theorem prefixAnswer_bound {m r} (D : Mat m r) (hr : 0 < r) (h : FullColRank D) :
    prefixAnswer D ≠ 0 ∧ FasterSVP.GDD26.norm (position D (prefixAnswer D)) ≤
      32*((r:ℝ)+1)^3 * lambda1 D := by
  by_cases small : r < 4
  · have s := basic_exact r D hr le_rfl h
    have nz : (basicMV D).out ≠ 0 := by
      intro e
      apply s.2.1
      rw [e]
      exact Matrix.mulVec_zero _
    simp only [prefixAnswer,small,↓reduceIte,query]
    refine ⟨nz,(A4Math.isShortest_norm_eq_lambda1 s).le.trans ?_⟩
    apply le_mul_of_one_le_left (lambda1_nonneg D)
    have one : (1:ℝ) ≤ ((r:ℝ)+1)^3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
    linarith
  · have big : 4 ≤ r := by omega
    have s := shortVia_bound basicMV D h (half r) (by unfold half; omega)
      (by unfold half; omega) (basic_exact _)
    simp only [prefixAnswer,small,↓reduceIte]
    exact ⟨s.1,s.2.trans (mul_le_mul_of_nonneg_right (half_factor big) (lambda1_nonneg D))⟩

private def prefixChange {m r} (P : Mat m r) : Change r :=
  let D := reverseDual P
  let W := (install D (prefixAnswer D)).out
  let X := returnDual W
  combine X (lll (applyChange P X)).out

private theorem prefixChange_unit {m r} (P : Mat m r) (h : FullColRank P) :
    IsUnit (prefixChange P).det :=
  combine_unit (returnDual_spec P h _ (install_unit_all _ _)).1 (lll_unit _)

private theorem prefixChange_inv_height {m r} (P : Mat m r) (h : FullColRank P) (hr : 0 < r) :
    (Real.sqrt (gsAt (applyChange P (prefixChange P)) (r-1) : ℝ))⁻¹ ≤
      32*((r:ℝ)+1)^3 * lambda1 (dual P) := by
  let D := reverseDual P
  let z := prefixAnswer D
  let W := (install D z).out
  let X := returnDual W
  let Y := applyChange P X
  obtain ⟨nz,b⟩ := prefixAnswer_bound D hr (rev_rank P h)
  have bound : FasterSVP.GDD26.norm (col (applyChange D W) ⟨0,hr⟩) ≤
      32*((r:ℝ)+1)^3 * lambda1 D := by
    change FasterSVP.GDD26.norm (col (D*intMatrixRat (install D z).out) ⟨0,hr⟩) ≤ _
    rw [col_mul_intMatrix]
    simp_rw [(install_head D (rev_rank P h) hr z nz).2]
    exact (norm_primitiveCoeffs_le D z nz).trans b
  obtain ⟨unit,eq⟩ := returnDual_spec P h W (install_unit_all _ _)
  have hy : FullColRank Y := fullColRank_mul_intMatrix P h _ unit
  change reverseDual Y = applyChange D W at eq
  rw [← eq,rev_head_norm Y hy hr,show lambda1 D = _ from lambda_reverseDual P] at bound
  apply le_trans _ bound
  apply inv_anti₀ (sqrt_gs Y hy (by omega))
  rw [prefixChange,change_combine]
  exact Real.sqrt_le_sqrt (by exact_mod_cast lll_last_at Y hy hr)

private theorem conditionAt_out {m d} (B : Mat m d) (U : Change d) (r : ℕ) :
    (conditionAt B U r).out =
      (tidy B (combine U (embed 0 (prefixChange (block (applyChange B U) 0 r))))).out := by
  by_cases small : r < 4 <;>
    simp only [conditionAt,prefixChange,prefixAnswer,Bind.bind,matRead,small,↓reduceIte]

private theorem conditionAt_unit {m d} (B : Mat m d) (h : FullColRank B) {U : Change d}
    (hu : IsUnit U.det) {r : ℕ} (hr : r ≤ d) : IsUnit (conditionAt B U r).out.det := by
  rw [conditionAt_out]
  exact tidy_unit _ (combine_unit hu (embed_unit 0 (by omega) _ (prefixChange_unit _
    (block_rank _ (fullColRank_mul_intMatrix _ h _ hu) 0 r (by omega)))))

private theorem conditionAt_keeps {m d} (B : Mat m d) (h : FullColRank B) {U : Change d}
    (hu : IsUnit U.det) {r n : ℕ} (hr : r ≤ n) (hn : n ≤ d) :
    Keeps (applyChange B U) (applyChange B (conditionAt B U r).out) n hn := by
  rw [conditionAt_out]
  apply keeps_trans _ (tidy_keeps _ _ _ hn)
  rw [change_combine]
  exact embed_keeps _ _ (prefixChange_unit _ (block_rank _ (fullColRank_mul_intMatrix _ h _ hu)
    0 _ (by omega))) hn (Or.inr (by omega))

private def prefixCondition {m d} (C : Mat m d) (j : Fin d) : Prop :=
  (Real.sqrt (gsAt C j.val : ℝ))⁻¹ ≤ 32*((d:ℝ)+1)^3 * lambda1 (dual (block C 0 (j.val+1)))

private theorem conditionAt_establishes {m d} (B : Mat m d) (h : FullColRank B) {U : Change d}
    (hu : IsUnit U.det) (j : Fin d) : prefixCondition (applyChange B (conditionAt B U (j.val+1)).out) j := by
  let C := applyChange B U
  let P := block C 0 (j.val+1)
  let V := prefixChange P
  let T := combine U (embed 0 V)
  let X := applyChange B T
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U hu
  have hp : FullColRank P := block_rank C hc 0 _ (by omega)
  have hv : IsUnit V.det := prefixChange_unit P hp
  have ht : IsUnit T.det := combine_unit hu (embed_unit 0 (by omega) V hv)
  have hx : FullColRank X := fullColRank_mul_intMatrix B h T ht
  have pre : block X 0 (j.val+1) = applyChange P V := by
    rw [show X = applyChange B (combine U (embed 0 V)) from rfl,change_combine]
    exact block_embed C hc V hv (by omega)
  have e := prefixChange_inv_height P hp (by omega)
  change (Real.sqrt (gsAt (applyChange P V) _ : ℝ))⁻¹ ≤ _ at e
  rw [← pre,gs_block_last X hx (p := 0) (r := j.val+1) (by omega) (by omega)] at e
  simp only [Nat.zero_add,Nat.add_sub_cancel] at e
  have eq := keeps_gs hx (fullColRank_mul_intMatrix B h _ (tidy_unit B ht)) j.isLt
    (tidy_keeps B T _ _) (tidy_keeps B T _ _)
  change gsAt (applyChange B (tidy B T).out) j.val = gsAt X j.val at eq
  unfold prefixCondition
  rw [prefix_dual_kept hc j.isLt (conditionAt_keeps B h hu le_rfl j.isLt),conditionAt_out,eq]
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ (lambda1_nonneg _)
  have le : ((j.val+1:ℕ):ℝ) ≤ d := by exact_mod_cast j.isLt
  gcongr

private theorem conditionAt_retains {m d} (B : Mat m d) (h : FullColRank B) {U : Change d}
    (hu : IsUnit U.det) (j : Fin d) {r : ℕ} (hr : r ≤ j.val) (prev : prefixCondition (applyChange B U) j) :
    prefixCondition (applyChange B (conditionAt B U r).out) j := by
  let C := applyChange B U
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U hu
  have hn : FullColRank (applyChange B (conditionAt B U r).out) :=
    fullColRank_mul_intMatrix B h _ (conditionAt_unit B h hu (r := r) (by omega))
  have lo := conditionAt_keeps B h hu hr j.isLt.le
  have hi := conditionAt_keeps B h hu (r := r) (by omega) j.isLt
  unfold prefixCondition
  rw [keeps_gs hc hn j.isLt lo hi,prefix_dual_kept hc j.isLt hi]
  exact prev

/-- MV13 Lem. 5.1 for the descending prefix implementation: later smaller
prefixes keep the last GS height already installed. ALNS20 §2.3 gives
monotonicity of that height through primal LLL. -/
theorem conditioned_dual {m d} (B : Mat m d) (hd : 0 < d) (h : FullColRank B) (j : Fin d) :
    let C := applyChange B (conditioner B).out
    let P := block C 0 (j.val+1)
    1 ≤ 32*((d : ℝ)+1)^3 * Real.sqrt (gsSq C j : ℝ) * lambda1 (dual P) := by
  let step := fun (U : Change d) (i : ℕ) => (conditionAt B U (i+1)).out
  have loop (s : ℕ) (hs : s ≤ d) (U : Change d) (hu : IsUnit U.det)
      (prev : s ≤ j.val → prefixCondition (applyChange B U) j) :
      prefixCondition (applyChange B ((List.range s).reverse.foldl step U)) j := by
    induction s generalizing U with
    | zero => exact prev (Nat.zero_le _)
    | succ s ih =>
      rw [List.range_succ,List.reverse_append]
      apply ih (by omega) (step U s) (conditionAt_unit B h hu hs)
      intro le
      rcases le.eq_or_lt with eq | lt
      · subst s
        exact conditionAt_establishes B h hu j
      · exact conditionAt_retains B h hu j lt (prev lt)
  let C := applyChange B (conditioner B).out
  have final : prefixCondition C j := by
    dsimp only [C,conditioner,conditionPrefix,Bind.bind]
    rw [List.take_of_length_le (by simp),fold_out_eq]
    exact loop d le_rfl _ (lll_unit B) (by intro hf; omega)
  have gp := sqrt_gs C (fullColRank_mul_intMatrix B h _ (conditioner_unit B h)) j.isLt
  change (Real.sqrt (gsAt C j.val : ℝ))⁻¹ ≤ _ at final
  rw [gsAt,dite_eq_left j.isLt] at final gp
  dsimp only
  simpa only [mul_assoc,mul_left_comm,mul_comm,C] using (inv_le_iff_one_le_mul₀ gp).mp final

/-- MV13 Lem. 5.1, ALNS20 Thm. 3.2 on each reversed dual at half rank.
The 1 / last-GS length is the length of the first reversed-dual vector. -/
theorem conditioned_heights : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
    LayerCap (applyChange B (conditioner B).out) (C*(d+1)^e) := by
  refine ⟨32,5,?_⟩
  intro m d B hd h j
  let C := applyChange B (conditioner B).out
  let P := block C 0 (j.val+1)
  have rc : FullColRank C := by
    exact fullColRank_mul_intMatrix _ h _ (conditioner_unit B h)
  dsimp only
  intro z
  obtain ⟨u,hu,ub⟩ := dual_parity_radius P (by omega) (block_rank _ rc 0 _ (by omega)) z
  refine ⟨u,hu,?_⟩
  let g := Real.sqrt (gsSq C j : ℝ)
  have ratio := conditioned_dual B hd h j
  change 1 ≤ 32*((d : ℝ)+1)^3*g*lambda1 (dual P) at ratio
  have nn : 0 ≤ g := Real.sqrt_nonneg _
  have nu : 0 ≤ FasterSVP.GDD26.norm (position P u) := Real.sqrt_nonneg _
  have idx : ((j.val+1 : ℕ) : ℝ) ≤ (d : ℝ)+1 := by exact_mod_cast (by omega : j.val+1 ≤ d+1)
  have bound : FasterSVP.GDD26.norm (position P u) ≤ (32*((d : ℝ)+1)^5)*g := by
    calc
      _ ≤ FasterSVP.GDD26.norm (position P u)*(32*((d : ℝ)+1)^3*g*lambda1 (dual P)) :=
        le_mul_of_one_le_right nu ratio
      _ = (32*((d : ℝ)+1)^3*g)*(FasterSVP.GDD26.norm (position P u)*lambda1 (dual P)) := by ring
      _ ≤ (32*((d : ℝ)+1)^3*g)*(((j.val+1 : ℕ) : ℝ)^2) :=
        mul_le_mul_of_nonneg_left ub (by positivity)
      _ ≤ (32*((d : ℝ)+1)^3*g)*(((d:ℝ)+1)^2) := by gcongr
      _ = _ := by ring
  have sq := pow_le_pow_left₀ nu bound 2
  have n₁ : 0 ≤ normSq (position P u) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have n₂ : 0 ≤ gsSq C j := by unfold gsSq normSq; positivity
  dsimp only [FasterSVP.GDD26.norm,g] at sq
  rw [Real.sq_sqrt (by exact_mod_cast n₁),mul_pow,Real.sq_sqrt (by exact_mod_cast n₂)] at sq
  exact_mod_cast sq

open private install_out completion_unit_all tidy_out from LinftySVP.Layered.Proofs.C5.Slide
open private ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private moveAt_out intervalCols block_projection matRead leading_rank combine_unit embed_unit install_unit_all
  primal_unit_all dualMove_unit_all return_unit_all moveAt_unit tidy_unit fold_out_eq from LinftySVP.Layered.Proofs.C5.Slide

private theorem Profile.weaken {α r o k k' p p'} (h : Profile (α := α) r o k p)
    (lim : k ≤ k') (more : p ≤ p') : Profile r o k' p' where
  admin := h.admin.trans more
  children q hq := by
    obtain ⟨pos,rank,full,sz,ops,ans⟩ := h.children q hq
    exact ⟨pos,rank.trans lim,full,sz.trans more,ops,ans⟩

private theorem Profile.bind {α β} {x : Run α} {f : α → Run β} {o k p q}
    (a : Profile x o k p) (b : Profile (f x.out) o k q) : Profile (x >>= f) o k (p+q) where
  admin := by
    have l := a.admin
    have r := b.admin
    change x.localOps+(f x.out).localOps+(x.calls++(f x.out).calls).length ≤ _
    rw [List.length_append]; omega
  children t mem := by
    change t ∈ x.calls++(f x.out).calls at mem
    rcases List.mem_append.mp mem with hx | hy
    · exact (a.weaken le_rfl (Nat.le_add_right ..)).children t hx
    · exact (b.weaken le_rfl (Nat.le_add_left ..)).children t hy

private theorem profile_empty {α} {x : Run α} (o : Oracle) (k p : ℕ) (no : x.calls = []) (fee : x.work ≤ p) :
    Profile x o k p := by
  constructor
  · simpa only [Run.work,no,List.map_nil,List.sum_nil,List.length_nil,Nat.add_zero] using fee
  · intro q mem; simp [no] at mem

private theorem profile_arithmetic {α} (x : α) (o : Oracle) (k w : ℕ) :
    Profile (arithmetic w x) o k (arithmeticFee w) := profile_empty _ _ _ rfl le_rfl

private theorem profile_pure {α} (x : α) (o : Oracle) (k : ℕ) : Profile (pure x : Run α) o k 0 :=
  profile_empty _ _ _ rfl le_rfl

private theorem profile_query (o : Oracle) {m r k} (B : Mat m r) (pos : 0 < r) (rk : r ≤ k)
    (full : FullColRank B) {w} (fee : arithmeticFee (width B+zwidth (o B).out)+1 ≤ w) (sz : width B ≤ w) :
    Profile (query o B) o k w where
  admin := fee
  children q hq := by
    change q ∈ [_] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨pos,rk,full,sz,rfl,rfl⟩

private theorem lll_no_calls {m d} (B : Mat m d) : (lll B).calls = [] := by
  have loop (f : ℕ) (U : Change d) : (lllLoop B f U).calls = [] := by
    induction f generalizing U with
    | zero => rfl
    | succ f ih =>
      rw [lll_one_charge]
      dsimp only
      split
      · rfl
      · exact ih _
  let f := 4*((lllPotential (denominator B) B).num.natAbs.size+1)
  change []++(lllLoop B f 1).calls = []
  rw [List.nil_append]; exact loop f 1

private theorem block_width {m d s} (B : Mat m d) (h : FullColRank B) (ws : width B ≤ s) (p r : ℕ)
    (inside : p+r ≤ d) : width (block B p r) ≤ 2*s+1+8579047*s^14 := by
  have sp : 1 ≤ s := by dsimp [width] at ws; omega
  have dm : m ≤ s := by dsimp [width] at ws; omega
  have dd : d ≤ s := by dsimp [width] at ws; omega
  have sz : size B ≤ s := by dsimp [width] at ws; omega
  have hpre : size (leading B p (by omega)) ≤ s := (size_column_block_le B (Fin.castLE (by omega : p ≤ d))
    (fun a b eq => Fin.ext (congrArg (fun t : Fin d => t.val) eq)) (by omega)).trans sz
  have hblock : size (intervalCols B p r inside) ≤ s := by
    apply le_trans _ sz
    apply size_column_block_le (f := fun j : Fin r => (⟨p+j.val,by omega⟩ : Fin d))
    · intro i j e; apply Fin.ext; have v := congrArg Fin.val e; dsimp at v; omega
    · omega
  have th := size_projectedBasis_polynomial _ _ sp dm (by omega) (by omega) hpre hblock
  rw [block_projection B h p r inside]
  dsimp only [width]
  change size (A4.orthogonalProjection _ * _) ≤ _ at th
  omega

private theorem reverse_dual_width {m r s} (B : Mat m r) (h : FullColRank B) (ws : width B ≤ s) :
    width (reverseDual B) ≤ 2*s+1+productSize s s (inverseSize s (productSize s s s)) := by
  have m' : m ≤ s := by dsimp [width] at ws; omega
  have r' : r ≤ s := by dsimp [width] at ws; omega
  have sz : size B ≤ s := by dsimp [width] at ws; omega
  have u := product_size_bound B _ m' r' r' sz (inverse_size_bound _ r'
    (product_size_bound B.transpose B r' m' r' ((size_transpose _).le.trans sz) sz))
  rw [← dual_formula B h] at u
  have row (i : Fin m) : (∑ j, (encRat (reverseDual B i j)).length) = ∑ j, (encRat (dual B i j)).length := by
    simp only [reverseDual,tabulate_eq]
    exact Equiv.sum_comp Fin.revPerm (fun j => (encRat (dual B i j)).length)
  have rev : size (reverseDual B) = size (dual B) := by
    rw [Encoding.size_eq_sum (reverseDual B),Encoding.size_eq_sum (dual B)]
    simp_rw [row]
  unfold width
  rw [rev]; omega

private theorem matrix_entries_width {m d s b} (ds : d ≤ s)
    (T : Mat m d) (ms : m ≤ s) (each : ∀ i j, (encRat (T i j)).length ≤ b) :
    width T ≤ 2*s+1+2*(2*s+1)+s*s*b := by
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => each i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have p : m*(d*b) ≤ s*s*b := by rw [Nat.mul_assoc]; gcongr
  have l := Encoding.encNat_length_le_value m
  have q := Encoding.encNat_length_le_value d
  unfold width
  rw [Encoding.size_eq_sum]; omega

private theorem embed_width {d r s} (p : ℕ) (U : Change r) (ds : d ≤ s) (ws : width (intMatrixRat U) ≤ s) :
    width (intMatrixRat (embed (d := d) p U)) ≤ 2*s+1+2*(2*s+1)+s*s*(s+10) := by
  apply matrix_entries_width ds _ ds
  intro i j
  change (encRat ((embed p U i j:ℤ):ℚ)).length ≤ _
  unfold embed
  split
  · rename_i h
    have e := single_encoding (intMatrixRat U) ⟨_,h.2.1⟩ ⟨_,h.2.2.2⟩
    exact e.trans (by dsimp [width] at ws; omega)
  · split <;> norm_num [Encoding.encRat_length]

private theorem return_width {d s} (U : Change d) (hu : IsUnit U.det) (ws : width (intMatrixRat U) ≤ s) :
    width (intMatrixRat (returnDual U)) ≤ 2*s+1+2*(2*s+1)+s*s*(inverseSize s s+10) := by
  have ds : d ≤ s := by dsimp [width] at ws; omega
  have unt := ArithmeticProof.cast_unit U hu
  have q : dual (intMatrixRat U) = (intMatrixRat U)⁻¹.transpose := by
    rw [dual_formula (intMatrixRat U) (Matrix.linearIndependent_cols_of_det_ne_zero unt.ne_zero),Matrix.mul_inv_rev,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unt,Matrix.one_mul,← Matrix.transpose_nonsing_inv]
  apply matrix_entries_width ds _ ds
  intro i j
  let y := (intMatrixRat U)⁻¹ j.rev i.rev
  have len : (encRat y).length ≤ inverseSize s s := (single_encoding _ _ _).trans
    (inverse_size_bound _ ds (by dsimp [width] at ws; omega))
  change (encRat ((returnDual U i j:ℤ):ℚ)).length ≤ _
  simp only [returnDual,tabulate_eq,q,Matrix.transpose_apply]
  change (encRat ((y.num:ℤ):ℚ)).length ≤ _
  simp only [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at len ⊢
  change 2*(y.num.natAbs.size+1)+3 ≤ _
  omega

private theorem block_height_at {m d p r} (B : Mat m d) (h : FullColRank B) (inside : p+r ≤ d)
    {i : ℕ} (hi : i < r) : gsAt (block B p r) i = gsAt B (p+i) := by
  rw [gsAt,dite_eq_left hi,block_gs B h inside,gsAt,dite_eq_left (by omega)]

private theorem tidy_height {m d} (B : Mat m d) (U : Change d) (i : ℕ) :
    gsAt (applyChange B (tidy B U).out) i = gsAt (applyChange B U) i := by
  by_cases hi : i < d
  · rw [gsAt,dite_eq_left hi,gsAt,dite_eq_left hi]
    apply Rat.cast_injective (α := ℝ)
    rw [gs_real,gs_real,tidy_out,change_combine]
    exact congrArg (fun x => ‖x‖^2) (reduceSuffix_gs (applyChange B U) 0 ⟨i,hi⟩)
  · simp [gsAt,hi]

private theorem install_tail_height {m r} (M : Mat m r) (hm : FullColRank M)
    (z : Coeff r) (i : ℕ) (hi : i < r-1) :
    let A := applyChange M (completion z)
    let tail := block A 1 (r-1)
    gsAt (applyChange M (install M z).out) (1+i) = gsAt (applyChange tail (lll tail).out) i := by
  dsimp only
  rw [install_out,tidy_height,change_combine]
  let A := applyChange M (completion z)
  let T := block A 1 (r-1)
  let W := (lll T).out
  have ha : FullColRank A := fullColRank_mul_intMatrix M hm _ (completion_unit_all z)
  have hw := lll_unit T
  have inside : 1+(r-1) ≤ r := by omega
  let Y := applyChange A (embed 1 W)
  have hy : FullColRank Y := fullColRank_mul_intMatrix A ha _ (embed_unit 1 inside W hw)
  change gsAt Y (1+i) = gsAt (applyChange T W) i
  rw [← block_height_at Y hy inside hi,block_embed A ha W hw inside]

/-- An LLL pass on any basis for the same block has GS lengths controlled by
the independent columns of the incoming block. -/
private theorem lll_same_gs {m r} (P : Mat m r) (h : FullColRank P) (U : Change r)
    (hu : IsUnit U.det) (a : ℕ) (mag : ColumnBound P a) (i : Fin r) :
    ‖gs (applyChange (applyChange P U) (lll (applyChange P U)).out) i‖ ≤ (2:ℝ)^(a+r) := by
  let Y := applyChange P U
  let L := applyChange Y (lll Y).out
  have hy : FullColRank Y := fullColRank_mul_intMatrix P h _ hu
  have same : SameLattice L P :=
    (sameLattice_mul_intMatrix Y _ (lll_unit Y)).trans (sameLattice_mul_intMatrix P _ hu)
  have e := lll_gs_le_independent_radius (lll_guarantee Y hy) (col P)
    (fun j => same.symm ▸ col_mem_lattice P j) h mag i
  have power : (2:ℝ)^((r:ℝ)/2) ≤ (2:ℝ)^r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [pow_add,mul_comm]
  exact e.trans (mul_le_mul_of_nonneg_right power (by positivity))

private theorem norm_gs_of_height {m r m' r'} {B : Mat m r} {C : Mat m' r'}
    (i : Fin r) (j : Fin r') (e : gsSq B i = gsSq C j) : ‖gs B i‖ = ‖gs C j‖ := by
  have sq := congrArg (fun x : ℚ => (x : ℝ)) e
  simp only [gs_real] at sq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

private theorem tidy_from_gs {m d} (B : Mat m d) (U : Change d) (a : ℕ)
    (mag : ∀ j, ‖gs (applyChange B U) j‖ ≤ (2:ℝ)^a) :
    ColumnBound (applyChange B (tidy B U).out) (a+d+1) := by
  have eq : applyChange B (tidy B U).out = reduceSuffix (applyChange B U) 0 := by
    rw [tidy_out,change_combine]
    rfl
  rw [eq]
  apply reduced_columns _ (reduceSuffix_sizeReduced _ 0 (by intros; omega))
  simpa only [reduceSuffix_gs] using mag

private theorem block_columns {m d a} (B : Mat m d) (h : FullColRank B) (mag : ColumnBound B a)
    (p r : ℕ) (inside : p+r ≤ d) : ColumnBound (block B p r) a := by
  intro j
  rw [block_projection B h p r inside]
  exact (A4.norm_orthogonalProjection_le _ (leading_rank B h p (by omega))
    (col (intervalCols B p r inside) j)).trans (mag ⟨p+j.val,by omega⟩)

private theorem install_gs {m r} (A : Mat m r) (h : FullColRank A) (hr : 0 < r)
    (a : ℕ) (mag : ColumnBound A a) (z : Coeff r) (nz : z ≠ 0)
    (head : FasterSVP.GDD26.norm (position A z) ≤ (2:ℝ)^a) (i : Fin r) :
    ‖gs (applyChange A (install A z).out) i‖ ≤ (2:ℝ)^(a+r) := by
  let C := applyChange A (install A z).out
  have unit := install_unit_all A z
  have hc : FullColRank C := fullColRank_mul_intMatrix A h _ unit
  by_cases first : i.val=0
  · have eq := (install_head A h hr z nz).2
    have c : FasterSVP.GDD26.norm (col C i) ≤ (2:ℝ)^a := by
      rw [show i=⟨0,hr⟩ from Fin.ext first]
      change FasterSVP.GDD26.norm (col (A*intMatrixRat (install A z).out) _) ≤ _
      rw [col_mul_intMatrix]
      simp_rw [eq]
      exact (norm_primitiveCoeffs_le A z nz).trans head
    exact ((gs_le_column C hc i).trans c).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  let l := Fin.last t
  let tail := block (applyChange A (completion z)) 1 (t+1-1)
  let T := applyChange tail (lll tail).out
  have ht : FullColRank tail := block_rank _ (fullColRank_mul_intMatrix A h _ (completion_unit_all z)) 1 _ (by omega)
  have tailEq (j : Fin (t+1)) (pos : 0 < j.val) :
      ‖gs C j‖ = ‖gs T ⟨j.val-1,by omega⟩‖ := by
    have eq := install_tail_height A h z (j.val-1) (by omega)
    rw [show 1+(j.val-1)=j.val by omega] at eq
    simp only [gsAt,dite_eq_left j.isLt,dite_eq_left (show j.val-1<t+1-1 by omega)] at eq
    exact norm_gs_of_height _ _ eq
  let b : Fin (t+1-1) := ⟨i.val-1,by omega⟩
  let e : Fin (t+1-1) := ⟨t-1,by omega⟩
  have chain := lll_squared_chain (lll_guarantee tail ht) b e (show b.val ≤ e.val by dsimp [b,e]; omega)
  change ‖gs T b‖^2 ≤ (2:ℝ)^(e.val-b.val)*‖gs T e‖^2 at chain
  have a1 := tailEq i (by omega)
  have a2 := tailEq l (show 0<t by omega)
  change ‖gs C i‖=‖gs T b‖ at a1
  change ‖gs C l‖=‖gs T e‖ at a2
  rw [← a1,← a2] at chain
  have same := sameLattice_mul_intMatrix A _ unit
  have last := gs_last_le_independent_radius C (col A) (fun j => same.symm ▸ col_mem_lattice A j) h mag
  have qw : (2:ℝ)^(e.val-b.val) ≤ ((2:ℝ)^(t+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [b,e]; omega)
  have result := chain.trans (mul_le_mul qw (pow_le_pow_left₀ (norm_nonneg _) last 2) (sq_nonneg _) (sq_nonneg _))
  rw [pow_add]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [mul_pow,mul_comm] using result

private theorem move_local_gs (o : Oracle) {m r k a} (P : Mat m r) (h : FullColRank P) (hr : 0 < r)
    (rk : r ≤ k) (ex : ExactUpTo o k) (mag : ColumnBound P a) (b : Bool) (j : Fin r) :
    ‖gs (applyChange P ((if b then dualMove o P else primal o P).out)) j‖ ≤ (2:ℝ)^(a+r) := by
  cases b with
  | false =>
    let z := (o P).out
    have sh := ex P hr rk h
    have nz : z ≠ 0 := fun e => sh.2.1 (show position P z = 0 from e ▸ position_zero P)
    have le := isShortest_norm_le_radius sh (col_mem_lattice P ⟨0,hr⟩) (h.ne_zero _) (mag _)
    exact install_gs P h hr a mag z nz le j
  | true =>
    let U := (primal o (reverseDual P)).out
    let X := returnDual U
    let A := applyChange P X
    let Z := combine X (lll A).out
    have ux := (returnDual_spec P h U (primal_unit_all o _)).1
    have out : (dualMove o P).out = (tidy P Z).out := by simp only [dualMove,Bind.bind,matRead,Z,A,X,U]
    have gs : gsSq (applyChange P (tidy P Z).out) j = gsSq (applyChange P Z) j := by
      have eq := tidy_height P Z j.val
      simpa only [gsAt,dite_eq_left j.isLt] using eq
    simp only [ite_true,out]
    rw [norm_gs_of_height _ _ gs,show applyChange P Z = applyChange A (lll A).out from change_combine _ _ _]
    exact lll_same_gs P h X ux _ mag j

private theorem move_columns (o : Oracle) {m d k a} (B : Mat m d) (h : FullColRank B) (U : Change d)
    (hu : IsUnit U.det) (mag : ColumnBound (applyChange B U) a) (p r : ℕ) (inside : p+r ≤ d)
    (hr : 0 < r) (rk : r ≤ k) (ex : ExactUpTo o k) (b : Bool) :
    ColumnBound (applyChange B (moveAt o B U p r b).out) (a+(2*d+1)) := by
  let C := applyChange B U
  let P := block C p r
  let V := (if b then dualMove o P else primal o P).out
  let T := combine U (embed p V)
  let Y := applyChange B T
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U hu
  have hp : FullColRank P := block_rank C hc _ _ inside
  have uv : IsUnit V.det := by
    cases b
    · exact primal_unit_all o P
    · exact dualMove_unit_all o P
  have ut : IsUnit T.det := combine_unit hu (embed_unit p inside V uv)
  have hy : FullColRank Y := fullColRank_mul_intMatrix B h _ ut
  have eq : block Y p r = applyChange P V := by rw [show Y=applyChange C (embed p V) from change_combine _ _ _]; exact block_embed C hc V uv inside
  rw [moveAt_out,show a+(2*d+1)=a+d+d+1 by omega]
  apply tidy_from_gs
  intro j
  change ‖gs Y j‖ ≤ (2:ℝ)^(a+d)
  by_cases inBlock : p ≤ j.val ∧ j.val < p+r
  · let i : Fin r := ⟨j.val-p,by omega⟩
    have sq := block_gs Y hy inside i
    rw [eq,show (⟨p+i.val,_⟩:Fin d) = j from Fin.ext (by dsimp [i]; omega)] at sq
    rw [← norm_gs_of_height _ _ sq]
    exact (move_local_gs o P hp hr rk ex (block_columns C hc mag _ _ inside) b i).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · have keep (s) (hs : s ≤ d) (outside : s ≤ p ∨ p+r ≤ s) : Keeps C Y s hs := by
      rw [show Y=applyChange C (embed p V) from change_combine _ _ _]
      exact embed_keeps C _ uv hs outside
    have sq := keeps_gs hc hy j.isLt (keep _ j.isLt.le (by omega)) (keep _ j.isLt (by omega))
    simp only [gsAt,dite_eq_left j.isLt] at sq
    rw [norm_gs_of_height _ _ sq]
    exact ((gs_le_column C hc j).trans (mag j)).trans (pow_le_pow_right₀ (by norm_num) (by omega))

private structure PrimitivePrice (s t : ℕ) : Prop where
  room : 16*(s+1) ≤ t
  fee : arithmeticFee (16*(s+1))+1 ≤ t
  mul : ∀ {m d r} (A : Mat m d) (B : Mat d r), width A ≤ s → width B ≤ s → width (A*B) ≤ t
  complete : ∀ {d} (z : Coeff d), d ≤ s → zwidth z ≤ s → z ≠ 0 → width (intMatrixRat (completion z)) ≤ t
  lll : ∀ {m d} (B : Mat m d), width B ≤ s → FullColRank B →
    (C5.lll B).work + width (intMatrixRat (C5.lll B).out) + width (applyChange B (C5.lll B).out) ≤ t
  block : ∀ {m d} (A : Mat m d) (p r : ℕ), FullColRank A → width A ≤ s → p+r ≤ d → width (C5.block A p r) ≤ t
  revDual : ∀ {m d} (A : Mat m d), FullColRank A → width A ≤ s → width (reverseDual A) ≤ t
  retDual : ∀ {d} (U : Change d), IsUnit U.det → width (intMatrixRat U) ≤ s → width (intMatrixRat (returnDual U)) ≤ t
  embed : ∀ {d r} (p : ℕ) (U : Change r), d ≤ s → width (intMatrixRat U) ≤ s → width (intMatrixRat (C5.embed (d := d) p U)) ≤ t
  coeff : ∀ {m d} (B : Mat m d) (z : Coeff d), FullColRank B → width B ≤ s →
    FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^(8*(s+1)) → zwidth z ≤ t
  change : ∀ {m d} (B : Mat m d) (U : Change d), FullColRank B → width B ≤ s →
    ColumnBound (applyChange B U) s → width (applyChange B U)+width (intMatrixRat U) ≤ t

private def primitiveTotal {α : Type} [CommSemiring α] (L C : α) (l c : ℕ) (s : α) :=
  16*(s+1)+(feePolynomial (16*(s+1))+1)+(2*s+1+productSize s s s)+C*(2*s)^c+L*s^l+
    (2*s+1+8579047*s^14)+(2*s+1+productSize s s (inverseSize s (productSize s s s)))+
    (2*s+1+2*(2*s+1)+s*s*(inverseSize s s+10))+(2*s+1+2*(2*s+1)+s*s*(s+10))+
    vectorWidth s (coefficientExponent s (8*(s+1)))+changesSize s s

private theorem primitive_price : ∃ p : Polynomial ℕ, ∀ s, PrimitivePrice s (p.eval s) := by
  obtain ⟨L,l,lll⟩ := lll_bits_work
  obtain ⟨C,c,comp⟩ := completion_bits
  refine ⟨primitiveTotal (Polynomial.C L) (Polynomial.C C) l c Polynomial.X,fun s => ?_⟩
  simp only [primitiveTotal,feePolynomial,productSize,coordinateSize,inverseSize,vectorWidth,
    coefficientExponent,changesSize,basisSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
  change PrimitivePrice s (primitiveTotal L C l c s)
  constructor
  · dsimp only [primitiveTotal]; omega
  · dsimp only [primitiveTotal,feePolynomial,arithmeticFee]; omega
  · intro m d r A B ha hb
    have hm : m ≤ s := by dsimp [width] at ha; omega
    have hd : d ≤ s := by dsimp [width] at ha; omega
    have hr : r ≤ s := by dsimp [width] at hb; omega
    have b := product_size_bound A B hm hd hr (by dsimp [width] at ha; omega : size A ≤ s)
      (by dsimp [width] at hb; omega : size B ≤ s)
    dsimp only [width,primitiveTotal]; omega
  · intro d z hd hz nz
    have b := (comp z nz).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (show d+zwidth z ≤ 2*s by omega) c))
    dsimp only [primitiveTotal]; omega
  · intro m d B hs full
    have b := (lll B full).trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_left hs l))
    dsimp only [primitiveTotal]; omega
  · intro m d B p r h ws inside
    have b := block_width B h ws p r inside
    dsimp only [primitiveTotal]; omega
  · intro m d B h ws
    have b := reverse_dual_width B h ws
    dsimp only [primitiveTotal]; omega
  · intro d U hu ws
    have b := return_width U hu ws
    dsimp only [primitiveTotal]; omega
  · intro d r p U ds hs
    have b := embed_width p U ds hs
    dsimp only [primitiveTotal]; omega
  · intro m d B z h ws mag
    have b := coefficient_width B h ws z mag
    dsimp only [primitiveTotal]; omega
  · intro m d B U h ws mag
    have b := changed_widths B h U ws mag
    dsimp only [primitiveTotal]; omega

private noncomputable def iteratePrice (p : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => Polynomial.X
  | n+1 => p.comp (iteratePrice p n)

private theorem price_succ {p : Polynomial ℕ} (base : ∀ s, PrimitivePrice s (p.eval s)) (s i : ℕ) :
    PrimitivePrice ((iteratePrice p i).eval s) ((iteratePrice p (i+1)).eval s) := by
  rw [iteratePrice,Polynomial.eval_comp]; exact base _

private theorem price_combine {s t d} (p : PrimitivePrice s t) (U V : Change d)
    (hu : width (intMatrixRat U) ≤ s) (hv : width (intMatrixRat V) ≤ s) :
    width (intMatrixRat (combine U V)) ≤ t := by
  simpa only [combine,intMatrixRat,Matrix.map_mul] using p.mul _ _ hu hv

private structure LocalChange {m d} (B : Mat m d) (r : Run (Change d)) (n : ℕ) : Prop where
  calls : r.calls = []
  work : r.work ≤ n
  change : width (intMatrixRat r.out) ≤ n
  basis : width (applyChange B r.out) ≤ n

private structure Prices (a : ℕ → ℕ) : Prop where
  step : ∀ i, PrimitivePrice (a i) (a (i+1))

private theorem Prices.shift {a : ℕ → ℕ} (P : Prices a) (n : ℕ) : Prices (fun i => a (n+i)) :=
  ⟨fun i => P.step (n+i)⟩

private theorem Prices.grow {a : ℕ → ℕ} (P : Prices a) : Monotone a :=
  monotone_nat_of_le_succ fun i => by have := (P.step i).room; omega

private theorem Prices.charge {a : ℕ → ℕ} (P : Prices a) (i : ℕ) {n : ℕ} (hn : n ≤ 16*(a i+1)) :
    arithmeticFee n ≤ a (i+1) := (fee_mono hn).trans ((Nat.le_add_right ..).trans (P.step i).fee)

private theorem tidy_budget {a : ℕ → ℕ} (prices : Prices a) {m d}
    (B : Mat m d) (h : FullColRank B) (U : Change d) (hu : IsUnit U.det) (bs : width B ≤ a 0)
    (us : width (intMatrixRat U) ≤ a 0) : LocalChange B (tidy B U) (a 4) := by
  have grow := prices.grow
  have P := prices.step
  let Y := applyChange B U
  let V := (tidy B U).out
  have yw : width Y ≤ a 1 := (P 0).mul _ _ bs us
  have hr : FullColRank Y := fullColRank_mul_intMatrix B h U hu
  have hdim : d ≤ a 1 := by dsimp [Y,width] at yw; omega
  have g := input_columns Y (a 1) yw
  have mag := tidy_from_gs B U (2*a 1) (fun j => (gs_le_column Y hr j).trans (g j))
  have ma : ColumnBound (applyChange B V) (a 2) := columnBound_mono mag (by
    have u : 16*(a 1+1) ≤ a 2 := (P 1).room; omega)
  have sizes : width (applyChange B V)+width (intMatrixRat V) ≤ a 3 := (P 2).change B V h (bs.trans (grow (by decide : 0 ≤ 2))) ma
  have y3 := yw.trans (grow (by decide : 1 ≤ 3))
  have s3 : a 0 ≤ a 3 := grow (by decide : 0 ≤ 3)
  have w : arithmeticFee (width B+width Y+width (intMatrixRat U)+width (intMatrixRat V)) ≤ a 4 :=
    (fee_mono (by omega : _ ≤ 16*(a 3+1))).trans ((Nat.le_add_right ..).trans (P 3).fee)
  have last := grow (by decide : 3 ≤ 4)
  refine ⟨rfl,?_,by change width (intMatrixRat V) ≤ a 4; omega,by change width (applyChange B V) ≤ a 4; omega⟩
  have cost : (tidy B U).work = arithmeticFee (width B+width Y+width (intMatrixRat U)+width (intMatrixRat V)) := by
    simp only [Y,V,tidy,matRead,arithmetic,Run.work,List.map_nil,List.sum_nil,Nat.add_zero]
  exact cost ▸ w

private theorem install_budget {a : ℕ → ℕ} (prices : Prices a) {m d}
    (B : Mat m d) (h : FullColRank B) (hd : 0 < d) (z : Coeff d) (nz : z≠0) (bs : width B ≤ a 0)
    (zs : zwidth z ≤ a 0) : LocalChange B (install B z) (a 11) := by
  have grow := prices.grow
  have P := prices.step
  have ge (i : ℕ) : a 0 ≤ a i := grow (Nat.zero_le _)
  have ds : d ≤ a 0 := by dsimp [width] at bs; omega
  let U := completion z
  let A := applyChange B U
  let T := block A 1 (d-1)
  let W := (lll T).out
  let V := combine U (embed 1 W)
  have us : width (intMatrixRat U) ≤ a 1 := (P 0).complete z ds zs nz
  have Y : width A ≤ a 2 := (P 1).mul _ _ (bs.trans (ge _)) us
  have u := completion_unit_all z
  have hr : FullColRank A := fullColRank_mul_intMatrix B h _ u
  have H : width T ≤ a 3 := (P 2).block A 1 (d-1) hr Y (by omega)
  have ht : FullColRank T := block_rank A hr 1 _ (by omega)
  have l : (lll T).work + width (intMatrixRat W) + width (applyChange T W) ≤ a 4 := (P 3).lll T H ht
  have f : arithmeticFee (width B+zwidth z+width A+width T+width (intMatrixRat U)) ≤ a 4 := by
    have a' := Y.trans (grow (by decide : 2 ≤ 3))
    have u' := us.trans (grow (by decide : 1 ≤ 3))
    have s' := ge 3
    exact (fee_mono (by omega : _ ≤ 16*(a 3+1))).trans ((Nat.le_add_right ..).trans (P 3).fee)
  have embedW := (P 4).embed 1 W (ds.trans (ge 4)) (by omega)
  have vw : width (intMatrixRat V) ≤ a 6 := price_combine (P 5) U _ (us.trans (grow (by decide : 1 ≤ 5))) embedW
  have vu : IsUnit V.det := combine_unit u (embed_unit 1 (by omega) _ (lll_unit T))
  have tidy : LocalChange B (C5.tidy B V) (a 10) :=
    tidy_budget (prices.shift 6) B h V vu (bs.trans (ge 6)) vw
  have data : (install B z).out = (C5.tidy B V).out := install_out B z
  have calls : (install B z).calls = (lll T).calls ++ (C5.tidy B V).calls := by simp only [install,matRead,Bind.bind,arithmetic,List.nil_append,V,T,A,U,W]
  have w : (install B z).work = arithmeticFee (width B+zwidth z+width A+width T+width (intMatrixRat U))+
      (lll T).work+(C5.tidy B V).work := by
    simp only [install,matRead,Bind.bind,arithmetic,Run.work,List.nil_append,List.map_append,List.sum_append,V,T,A,U,W]
    omega
  have a4 := grow (by decide : 4 ≤ 10)
  have room : 16*(a 10+1) ≤ a 11 := (P 10).room
  obtain ⟨tc,tw,tx,ty⟩ := tidy
  refine ⟨by rw [calls,lll_no_calls T,tc]; rfl,by rw [w]; omega,?_,?_⟩
  · rw [data]; exact tx.trans (grow (by decide : 10 ≤ 11))
  · rw [data]; exact ty.trans (grow (by decide : 10 ≤ 11))

private structure ProfiledChange {m d} (B : Mat m d) (r : Run (Change d)) (o : Oracle) (k n : ℕ) : Prop where
  trace : Profile r o k n
  change : width (intMatrixRat r.out) ≤ n
  basis : width (applyChange B r.out) ≤ n

private theorem shortest_digits {s t m r} (pr : PrimitivePrice s t) (o : Oracle) (k : ℕ) (P : Mat m r)
    (pos : 0 < r) (rk : r ≤ k) (h : FullColRank P) (oex : ExactUpTo o k) (ws : width P ≤ s) :
    (o P).out ≠ 0 ∧ zwidth (o P).out ≤ t := by
  have sh := oex P pos rk h
  refine ⟨fun e => sh.2.1 (show position P (o P).out = 0 from e ▸ position_zero P),?_⟩
  apply pr.coeff P _ h ws
  have mag := isShortest_norm_le_radius sh (col_mem_lattice P ⟨0,pos⟩) (h.ne_zero _) (input_columns P s ws _)
  exact mag.trans (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem primal_budget {a : ℕ → ℕ} (pr : Prices a) (o : Oracle) {m r k} (B : Mat m r)
    (h : FullColRank B) (hr : 0 < r) (rk : r ≤ k) (ex : ExactUpTo o k) (ws : width B ≤ a 0) :
    ProfiledChange B (primal o B) o k (a 13) := by
  let z := (o B).out
  obtain ⟨nz,zw⟩ := shortest_digits (pr.step 0) o k B hr rk h ex ws
  have s1 : width B ≤ a 1 := ws.trans (pr.grow (by decide : 0 ≤ 1))
  have f : arithmeticFee (width B+zwidth z)+1 ≤ a 2 := by
    have b := fee_mono (show width B+zwidth z ≤ 16*(a 1+1) by change zwidth z ≤ a 1 at zw; omega)
    exact (Nat.add_le_add_right b 1).trans (pr.step 1).fee
  have q := profile_query o B hr rk h f (s1.trans (pr.grow (by decide : 1 ≤ 2)))
  have ins : LocalChange B (install B z) (a 12) := install_budget (pr.shift 1) B h hr z nz s1 zw
  have ip := profile_empty o k _ ins.calls ins.work
  have g : a 2 ≤ a 12 := pr.grow (by decide)
  have scale : 16*(a 12+1) ≤ a 13 := (pr.step 12).room
  exact ⟨(q.bind (f := install B) ip).weaken le_rfl (by omega),
    ins.change.trans (pr.grow (by decide)),ins.basis.trans (pr.grow (by decide))⟩

private theorem dual_move_budget {a : ℕ → ℕ} (pr : Prices a) (o : Oracle) {m r k} (B : Mat m r)
    (h : FullColRank B) (hr : 0 < r) (rk : r ≤ k) (ex : ExactUpTo o k) (ws : width B ≤ a 0) :
    ProfiledChange B (dualMove o B) o k (a 23) := by
  let D := reverseDual B
  let U := (primal o D).out
  let V := returnDual U
  let C := applyChange B V
  let W := (lll C).out
  let T := combine V W
  have dw : width D ≤ a 1 := (pr.step 0).revDual B h ws
  have prD : ProfiledChange D (primal o D) o k (a 14) := primal_budget (pr.shift 1) o D
    (rev_rank B h) hr rk ex dw
  have u : IsUnit U.det := primal_unit_all o D
  have v := (returnDual_spec B h U u).1
  have vs : width (intMatrixRat V) ≤ a 15 := (pr.step 14).retDual U u prD.change
  have c : width C ≤ a 16 := (pr.step 15).mul _ _ (ws.trans (pr.grow (by decide : 0≤15))) vs
  have hc : FullColRank C := fullColRank_mul_intMatrix B h _ v
  have ll : (lll C).work+width (intMatrixRat W)+width (applyChange C W) ≤ a 17 := (pr.step 16).lll C c hc
  have lp := profile_empty o k (a 17) (lll_no_calls C) (by omega)
  have tw : width (intMatrixRat T) ≤ a 18 := price_combine (pr.step 17) V W
    (vs.trans (pr.grow (by decide : 15≤17))) (by omega)
  have tidy : LocalChange B (C5.tidy B T) (a 22) := tidy_budget (pr.shift 18) B h T
    (combine_unit v (lll_unit C)) (ws.trans (pr.grow (by decide : 0≤18))) tw
  have tc := profile_empty o k _ tidy.calls tidy.work
  let x := width B+width D
  let y := width C+width (intMatrixRat U)+width (intMatrixRat V)
  have f1 : arithmeticFee x ≤ a 2 := pr.charge 1 (by
    have b := ws.trans (pr.grow (by decide : 0≤1)); dsimp [x]; omega)
  have f2 : arithmeticFee y ≤ a 17 := pr.charge 16 (by
    have q := prD.change.trans (pr.grow (by decide : 14≤16))
    change width (intMatrixRat U) ≤ a 16 at q
    have u := vs.trans (pr.grow (by decide : 15≤16)); dsimp [y]; omega)
  have traceBound : Profile (dualMove o B) o k (arithmeticFee x+(a 14+(arithmeticFee y+(a 17+a 22)))) := by
    unfold dualMove
    simp only [matRead]
    apply (profile_arithmetic () o k x).bind
    apply prD.trace.bind
    apply (profile_arithmetic () o k y).bind
    exact lp.bind (f := fun W => C5.tidy B (combine V W)) tc
  have out : (dualMove o B).out = (C5.tidy B T).out := by simp only [dualMove,matRead,Bind.bind,C,T,V,U,W,D]
  -- The trace includes the primal query even when its surrounding tour rejects the proposal.
  have sz : arithmeticFee x+(a 14+(arithmeticFee y+(a 17+a 22))) ≤ a 23 := by
    have r : 16*(a 22+1) ≤ a 23 := (pr.step 22).room
    have g := pr.grow (by decide : 2≤22)
    have g := pr.grow (by decide : 14≤22)
    have g := pr.grow (by decide : 17≤22)
    omega
  refine ⟨traceBound.weaken le_rfl sz,?_,?_⟩ <;> rw [out]
  · exact tidy.change.trans (pr.grow (by decide))
  · exact tidy.basis.trans (pr.grow (by decide))

private theorem move_budget {a : ℕ → ℕ} (pr : Prices a) (o : Oracle) {m d k} (B : Mat m d)
    (h : FullColRank B) (U : Change d) (hu : IsUnit U.det) (bs : width B ≤ a 0)
    (us : width (intMatrixRat U) ≤ a 0) (p r : ℕ) (inside : p+r ≤ d) (hr : 0 < r)
    (rk : r ≤ k) (ex : ExactUpTo o k) (dualSide : Bool) :
    ProfiledChange B (moveAt o B U p r dualSide) o k (a 32) := by
  let C := applyChange B U
  let A := block C p r
  let call := if dualSide then dualMove o A else primal o A
  let V := call.out
  let T := combine U (embed p V)
  have cw : width C ≤ a 1 := (pr.step 0).mul _ _ bs us
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U hu
  have aw : width A ≤ a 2 := (pr.step 1).block C p r hc cw inside
  have ha : FullColRank A := block_rank C hc p r inside
  have ds : d ≤ a 0 := by dsimp [width] at bs; omega
  have mv : ProfiledChange A call o k (a 25) := by
    cases dualSide with
    | true => exact dual_move_budget (pr.shift 2) o A ha hr rk ex aw
    | false =>
      have m : ProfiledChange A (primal o A) o k (a 15) := primal_budget (pr.shift 2) o A ha hr rk ex aw
      have le := pr.grow (by decide : 15≤25)
      exact ⟨m.trace.weaken le_rfl le,m.change.trans le,m.basis.trans le⟩
  have uv : IsUnit V.det := by cases dualSide <;> [exact primal_unit_all o A; exact dualMove_unit_all o A]
  have em : width (intMatrixRat (embed (d := d) p V)) ≤ a 26 := (pr.step 25).embed p V
    (ds.trans (pr.grow (by decide : 0≤25))) mv.change
  have ct : width (intMatrixRat T) ≤ a 27 := price_combine (pr.step 26) U _
    (us.trans (pr.grow (by decide : 0≤26))) em
  have tidy : LocalChange B (C5.tidy B T) (a 31) := tidy_budget (pr.shift 27) B h T
    (combine_unit hu (embed_unit p inside V uv)) (bs.trans (pr.grow (by decide : 0≤27))) ct
  let w := width B+width C+width A+width (intMatrixRat U)
  have f : arithmeticFee w ≤ a 3 := pr.charge 2 (by
    have g := pr.grow (by decide : 0≤2); have g := pr.grow (by decide : 1≤2); dsimp [w]; omega)
  have traceBound : Profile (moveAt o B U p r dualSide) o k (arithmeticFee w+(a 25+a 31)) := by
    unfold moveAt
    simp only [matRead]
    apply (profile_arithmetic () o k w).bind
    have e := mv.trace.bind (f := fun V => C5.tidy B (combine U (embed p V))) (profile_empty _ _ _ tidy.calls tidy.work)
    cases dualSide <;> exact e
  have out := moveAt_out o B U p r dualSide
  have le31 : a 31 ≤ a 32 := pr.grow (by decide)
  refine ⟨traceBound.weaken le_rfl ?_,?_,?_⟩
  · have g := pr.grow (by decide : 3≤31); have g := pr.grow (by decide : 25≤31)
    have un : 16*(a 31+1) ≤ a 32 := (pr.step 31).room
    omega
  · rw [out]; exact tidy.change.trans le31
  · rw [out]; exact tidy.basis.trans le31
open private tour_result from LinftySVP.Layered.Proofs.C5.Slide

private theorem profile_fold {α β} (L : List α) (f : β → α → Run β) (P : β → ℕ → Prop)
    (o : Oracle) (k dx cap M : ℕ)
    (each : ∀ j ∈ L, ∀ U a, P U a → a+dx ≤ cap →
      Profile (f U j) o k M ∧ P (f U j).out (a+dx)) (U : β) (a : ℕ) (start : P U a)
    (room : a+L.length*dx ≤ cap) :
    Profile (L.foldlM f U) o k (L.length*M) ∧ P (L.foldlM f U).out (a+L.length*dx) := by
  induction L generalizing U a with
  | nil => simpa only [List.foldlM_nil,List.length_nil,Nat.zero_mul,Nat.add_zero,Pure.pure,paid]
      using And.intro (profile_pure U o k) start
  | cons j L ih =>
    simp only [List.length_cons,Nat.succ_mul] at room
    obtain ⟨pr,st⟩ := each j (by simp) U a start (by omega)
    have tail := ih (fun i hi => each i (List.mem_cons_of_mem j hi)) _ _ st (by omega)
    rw [List.foldlM_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    exact ⟨(pr.bind tail.1).weaken le_rfl (by omega),by change P (L.foldlM f (f U j).out).out _; simpa only [Nat.add_assoc,Nat.add_comm dx] using tail.2⟩

private def SlideState {m d} (B : Mat m d) (U : Change d) (a : ℕ) : Prop :=
  IsUnit U.det ∧ ColumnBound (applyChange B U) a

private theorem SlideState.mono {m d a b} {B : Mat m d} {U : Change d} (st : SlideState B U a)
    (le : a ≤ b) : SlideState B U b := ⟨st.1,columnBound_mono st.2 le⟩

private structure TourPrice {m d} (B : Mat m d) (o : Oracle) (k cap M : ℕ) : Prop where
  move : ∀ U a, SlideState B U a → a ≤ cap → ∀ p r, p+r ≤ d → 0 < r → r ≤ k → ∀ side,
    Profile (moveAt o B U p r side) o k M
  test : ∀ P Q, SlideState B P cap → SlideState B Q cap →
    arithmeticFee (width (applyChange B P)+width (applyChange B Q)) ≤ M

private theorem sweep_budget (o : Oracle) {m d k cap M} (B : Mat m d) (h : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (pr : TourPrice B o k cap M)
    (U : Change d) (a : ℕ) (st : SlideState B U a) (room : a+(d+2)*(2*d+1) ≤ cap) :
    Profile (primalSweep o B k U) o k ((d+2)*M) ∧
    SlideState B (primalSweep o B k U).out (a+(d+2)*(2*d+1)) := by
  let q := d-k
  let L := List.range (max (k-1) q-q+1)
  let dx := 2*d+1
  have len : L.length ≤ d+1 := by simp only [L,List.length_range,q]; omega
  have first := pr.move U a st (by omega) 0 q (by dsimp [q]; omega) (by dsimp [q]; omega) hk false
  let T := (moveAt o B U 0 q false).out
  have next : SlideState B T (a+dx) := ⟨moveAt_unit o B U st.1 (by dsimp [q]; omega) false,
    move_columns o B h U st.1 st.2 0 q (by dsimp [q]; omega) (by dsimp [q]; omega) hk ex false⟩
  have bound := Nat.mul_le_mul_right dx len
  have room' : (a+dx)+L.length*dx ≤ cap := by
    change a+(d+2)*dx ≤ cap at room; rw [Nat.succ_mul] at room; omega
  have tail := profile_fold L (fun t j => moveAt o B t (q+j) (d-(q+j)) false) (SlideState B) o k dx cap M
    (fun j mem S c st free => by
      have mj := List.mem_range.mp mem
      change j < max (k-1) q-q+1 at mj
      have range : q+j < d := by dsimp [q] at *; omega
      have rk : d-(q+j) ≤ k := by dsimp [q]; omega
      have inside : q+j+(d-(q+j)) ≤ d := by omega
      exact ⟨pr.move S c st (by omega) _ _ inside (by omega) rk false,
        moveAt_unit o B S st.1 inside false,
        move_columns o B h S st.1 st.2 _ _ inside (by omega) rk ex false⟩) T (a+dx) next room'
  refine ⟨(first.bind (f := fun T => L.foldlM (fun S j => moveAt o B S (q+j) (d-(q+j)) false) T)
    tail.1).weaken le_rfl ?_,tail.2.mono ?_⟩
  · have := Nat.mul_le_mul_right M len
    rw [Nat.succ_mul (d+1)]; omega
  · change a+dx+L.length*dx ≤ a+(d+2)*dx
    rw [Nat.succ_mul (d+1)]; omega

private theorem tour_budget (o : Oracle) {m d k cap M} (B : Mat m d) (h : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (pr : TourPrice B o k cap M)
    (U : Change d) (a : ℕ) (st : SlideState B U a) (room : a+(d+3)*(2*d+1) ≤ cap) :
    Profile (tour o B k U) o k ((d+4)*M) ∧
    SlideState B (tour o B k U).out.2 (a+(d+3)*(2*d+1)) := by
  let dx := 2*d+1
  let c := a+(d+2)*dx
  let e := a+(d+3)*dx
  have ce : c+dx=e := by dsimp [c,e]; ring
  have ce' : c ≤ e := by omega
  have eq : e ≤ cap := room
  obtain ⟨sweep,sp⟩ := sweep_budget o B h hq hk ex pr U a st (ce'.trans eq)
  let P := (primalSweep o B k U).out
  let q := d-k
  let Q := (moveAt o B P 1 q true).out
  have inside : 1+q ≤ d := by dsimp [q]; omega
  have mv := pr.move P c sp (by omega) 1 q inside (by dsimp [q]; omega) hk true
  have sq : SlideState B Q e := ⟨moveAt_unit o B P sp.1 inside true,ce ▸
    move_columns o B h P sp.1 sp.2 1 q inside (by dsimp [q]; omega) hk ex true⟩
  let K := width (applyChange B P)+width (applyChange B Q)
  have fee : arithmeticFee K ≤ M := pr.test P Q (sp.mono (ce'.trans eq)) (sq.mono eq)
  let result := if 4*gsAt (applyChange B P) q < gsAt (applyChange B Q) q then (true,Q) else (false,P)
  have val : (tour o B k U).out = result := tour_result o B k U
  have tr : Profile (tour o B k U) o k ((d+2)*M+(M+(arithmeticFee K+0))) := by
    unfold tour
    simp only [matRead]
    apply sweep.bind
    apply mv.bind
    apply (profile_arithmetic () o k K).bind
    split <;> exact profile_pure _ _ _
  refine ⟨tr.weaken le_rfl (by nlinarith only [fee]),?_⟩
  rw [val]; dsimp only [result]; split
  · exact sq
  · exact sp.mono ce'

private theorem slide_loop_budget (o : Oracle) {m d k cap M} (B : Mat m d) (h : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (pr : TourPrice B o k cap M)
    (f : ℕ) (U : Change d) (a : ℕ) (st : SlideState B U a)
    (room : a+f*((d+3)*(2*d+1)) ≤ cap) :
    Profile (slideLoop o B k f U) o k (f*((d+4)*M)+1) ∧
    SlideState B (slideLoop o B k f U).out cap := by
  induction f generalizing a U with
  | zero =>
    refine ⟨profile_empty o k _ rfl (by simp [slideLoop,paid,Run.work]),st.mono (by omega)⟩
  | succ f ih =>
    let e := a+(d+3)*(2*d+1)
    rw [Nat.succ_mul] at room
    obtain ⟨tourPr,ts⟩ := tour_budget o B h hq hk ex pr U a st (by omega)
    let T := (tour o B k U).out
    let F := fun z : Bool × Change d => if z.1 then slideLoop o B k f z.2 else pure z.2
    have child : Profile (F T) o k (f*((d+4)*M)+1) ∧ SlideState B (F T).out cap := by
      cases hit : T.1
      · have p : F T = pure T.2 := by simp [F,hit]
        rw [p]
        exact ⟨(profile_pure _ _ _).weaken le_rfl (Nat.zero_le _),ts.mono (by omega)⟩
      · have p : F T = slideLoop o B k f T.2 := by simp [F,hit]
        rw [p]; exact ih _ e ts (by dsimp [e]; omega)
    have run : slideLoop o B k (f+1) U = tour o B k U >>= F := by
      rw [slideLoop]
    rw [run]
    exact ⟨(tourPr.bind child.1).weaken le_rfl (by rw [Nat.succ_mul f]; omega),child.2⟩

private def slideFuelBound {α : Type} [CommSemiring α] (s : α) := 6*s*s+2
private def slideExponent {α : Type} [CommSemiring α] (s : α) := 2*s+slideFuelBound s*((s+3)*(2*s+1))
private def slideSize {α : Type} [CommSemiring α] (s : α) := s+changesSize s (slideExponent s)+slideFuelBound s+1

private theorem prefix_fuel {m d} (B : Mat m d) (h : FullColRank B) {q} (hq : q ≤ d) :
    (prefixVolume (denominator B) B q).num.natAbs.size+1 ≤ slideFuelBound (width B) := by
  obtain ⟨n,_,eq⟩ := prefix_integer B h _ hq
  have lim := (initial_volume_bounds B h).1 q
  rw [eq] at lim ⊢
  simp only [Rat.num_natCast,Int.natAbs_natCast]
  have u : n ≤ 2^(6*width B*d) := by exact_mod_cast lim
  have ds : d ≤ width B := by unfold width; omega
  have a := Nat.mul_le_mul_left (6*width B) ds
  have sz := Nat.size_le.mpr (u.trans_lt (Nat.pow_lt_pow_right (by decide) (show 6*width B*d < 6*width B*d+1 by omega)))
  unfold slideFuelBound
  omega

private theorem short_account (p : Polynomial ℕ) (pp : ∀ s, PrimitivePrice s (p.eval s))
    (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (h : FullColRank B) (hq : 2 ≤ d-k)
    (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    let s := width B
    let M := (iteratePrice p 34).eval (slideSize s)
    Profile (shortVia o B k) o k ((slideFuelBound s*(s+4)+5)*(M+1)) := by
  let s := width B
  let b := slideExponent s
  let x := slideSize s
  let a := fun j => (iteratePrice p j).eval x
  have P : Prices a := ⟨price_succ pp x⟩
  have zero : a 0 = x := Polynomial.eval_X
  let M := a 34
  have ds : d ≤ s := by dsimp [s,width]; omega
  have dim : d ≤ a 0 := by rw [zero]; dsimp [x,slideSize]; omega
  have ws : width B ≤ a 0 := by rw [zero]; change s ≤ slideSize s; unfold slideSize; omega
  have get (U : Change d) (st : SlideState B U b) :
      width (applyChange B U)+width (intMatrixRat U) ≤ a 0 := by
    rw [zero]
    exact (changed_widths B h U le_rfl st.2).trans (by change changesSize s b ≤ s+changesSize s b+slideFuelBound s+1; omega)
  have tpr : TourPrice B o k b M := by
    constructor
    · intro U c st room i r inner hr rank side
      have w := get U (st.mono room)
      exact (move_budget P o B h U st.1 ws (by omega) i r inner hr rank ex side).trace.weaken
        le_rfl (P.grow (by decide : 32 ≤ 34))
    · intro U V su sv
      have cu := get U su
      have cv := get V sv
      exact (P.charge 0 (by omega)).trans (P.grow (by decide : 1 ≤ 34))
  let q := prefixVolume (denominator B) B (d-k)
  let f := q.num.natAbs.size+1
  have fu : f ≤ slideFuelBound s := prefix_fuel B h (Nat.sub_le ..)
  have start : SlideState B 1 (2*s) := ⟨by simp,by rw [ArithmeticProof.initial_basis]; exact input_columns B s le_rfl⟩
  have enough : 2*s+f*((d+3)*(2*d+1)) ≤ b := by dsimp only [b,slideExponent]; gcongr
  have loop := slide_loop_budget o B h hq hk ex tpr f 1 (2*s) start enough
  let U := (slide o B k).out
  have su : SlideState B U b := loop.2
  let C := applyChange B U
  let H := block C 0 k
  have u := get U su
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U su.1
  have hp : FullColRank H := block_rank C hc 0 k (by omega)
  have hw : width H ≤ a 1 := (P.step 0).block C 0 k hc (by change width C+width (intMatrixRat U) ≤ _ at u; omega) (by omega)
  have answer := shortest_digits (P.step 1) o k H (by omega) le_rfl hp ex hw
  let z := (o H).out
  have zw : zwidth z ≤ a 2 := answer.2
  have h2 : width H ≤ a 2 := hw.trans (P.grow (by decide : 1≤2))
  have queryF : arithmeticFee (width H+zwidth z)+1 ≤ a 3 :=
    (Nat.add_le_add_right (fee_mono (by omega : _ ≤ 16*(a 2+1))) 1).trans (P.step 2).fee
  have queryP := profile_query o H (by omega) le_rfl hp queryF (hw.trans (P.grow (by decide : 1≤3)))
  let first := width B+q.num.natAbs.size
  let last := width B+width C+width H+width (intMatrixRat U)+zwidth z
  have num : q.num.natAbs.size ≤ a 0 := by rw [zero]; dsimp [f] at fu; dsimp [x,slideSize]; omega
  have f1 : arithmeticFee first ≤ M := (P.charge 0 (by dsimp only [first]; omega)).trans (P.grow (by decide : 1≤34))
  have f2 : arithmeticFee last ≤ M := by
    have low := P.grow (by decide : 0≤2)
    change width C+width (intMatrixRat U) ≤ a 0 at u
    exact (P.charge 2 (by dsimp only [last]; omega)).trans (P.grow (by decide : 3≤34))
  have Q : Profile (slide o B k) o k (arithmeticFee first+(f*((d+4)*M)+1)) :=
    (profile_arithmetic () o k first).bind (f := fun _ => slideLoop o B k f 1) loop.1
  have traceBound : Profile (shortVia o B k) o k
      ((arithmeticFee first+(f*((d+4)*M)+1))+(a 3+(arithmeticFee last+0))) := by
    unfold shortVia
    simp only [matRead]
    apply Q.bind
    apply queryP.bind
    apply (profile_arithmetic () o k last).bind
    exact profile_pure _ _ _
  apply traceBound.weaken le_rfl
  have low : a 3 ≤ M := P.grow (by decide)
  have charged := Nat.mul_le_mul_right M (Nat.mul_le_mul fu (show d+4 ≤ s+4 by omega))
  change _ ≤ (slideFuelBound s*(s+4)+5)*(M+1)
  nlinarith only [f1,f2,low,charged,Nat.zero_le (slideFuelBound s*(s+4)),Nat.zero_le M]

/-- ALNS20 Thm. 3.3, bit/call analysis for a single invocation. Local work
counts every primal and proposed dual move (including a rejected one).
The exact oracle's nested charges stay in its own Query entries. -/
theorem shortVia_profile : ∃ C e : ℕ, ∀ (o : Oracle) {m d} (B : Mat m d) (k : ℕ),
    FullColRank B → 2 ≤ d-k → d-k ≤ k → ExactUpTo o k →
    Profile (shortVia o B k) o k (C*(width B)^e) := by
  obtain ⟨p,pp⟩ := primitive_price
  let X := (Polynomial.X : Polynomial ℕ)
  let price := (slideFuelBound X*(X+4)+5)*((iteratePrice p 34).comp (slideSize X)+1)
  obtain ⟨K,e,bound⟩ := polynomial_growth price
  refine ⟨K,e,?_⟩
  intro o m d B k h hq hk ex
  have b := bound ⟨width B,by dsimp [width]; omega⟩
  simp only [price,X,slideFuelBound,slideSize,slideExponent,changesSize,coordinateSize,basisSize,inverseSize,
    productSize,sizeArgument,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X] at b
  exact (short_account p pp o B k h hq hk ex).weaken le_rfl b

open FasterSVP.GDD26.A4Math

private theorem projected_block {n} (B : RationalBasis n) (j : Fin n) :
    projected B j = block B j.val (n-j.val) := by
  ext a b
  have inside : j.val+b.val < n := by omega
  have indices : Finset.Iio j = Finset.univ.filter (fun t : Fin n => t.val < j.val) := by
    ext t
    simp only [Finset.mem_Iio,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  simp only [projected,block,tabulate_eq,dite_eq_left inside,indices,Finset.sum_filter,col]

private theorem read_round {n} (B : RationalBasis n) (j : Fin n) :
    let M := projected B j
    (oneRound B j).out = reduceSuffix (liftSuffix B j (install M (selectCoeff M).out).out) j.val := by
  simp only [oneRound,Bind.bind,Pure.pure,paid,matRead]

private theorem round_tail_chain {n} (B : RationalBasis n) (h : B.det ≠ 0) (j i k : Fin n)
    (ji : j < i) (ik : i ≤ k) :
    gsSq (oneRound B j).out i ≤ (2:ℚ)^n * gsSq (oneRound B j).out k := by
  let r := n-j.val
  let M := projected B j
  let z := (selectCoeff M).out
  let U := (install M z).out
  let A := applyChange M (completion z)
  let T := block A 1 (r-1)
  let L := applyChange T (lll T).out
  let Y := liftSuffix B j U
  have hb := Matrix.linearIndependent_cols_of_det_ne_zero h
  have eqM : M = block B j.val r := projected_block B j
  have inside : j.val+r ≤ n := by dsimp [r]; omega
  have hm : FullColRank M := eqM ▸ block_rank B hb j.val r inside
  have ha : FullColRank A := fullColRank_mul_intMatrix M hm _ (completion_unit_all z)
  have ht : FullColRank T := block_rank A ha 1 _ (by dsimp [r]; omega)
  have hu : IsUnit U.det := install_unit_all M z
  have hy : FullColRank Y := fullColRank_mul_intMatrix B hb _ (embed_unit j.val inside U hu)
  have read (s : Fin n) (hs : j < s) :
      gsSq (oneRound B j).out s = gsSq L ⟨s.val-j.val-1,by dsimp [r]; omega⟩ := by
    let a := s.val-j.val-1
    have h₂ : a < r-1 := by dsimp [r,a]; omega
    have h₁ : 1+a < r := by omega
    have proj : block Y j.val r = applyChange M U := by
      rw [eqM]
      exact block_embed B hb U hu inside
    have ht' := install_tail_height M hm z a h₂
    change gsAt (applyChange M U) (1+a) = gsAt L a at ht'
    rw [← proj,block_height_at Y hy inside h₁,show j.val+(1+a)=s.val by dsimp [a]; omega] at ht'
    simp only [gsAt,dite_eq_left s.isLt,dite_eq_left h₂] at ht'
    rw [read_round]
    apply Rat.cast_injective (α := ℝ)
    rw [gs_real,reduceSuffix_gs]
    change ‖gs Y s‖^2 = _
    rw [← gs_real,ht']
  rw [read i ji,read k (lt_of_lt_of_le ji ik)]
  let a : Fin (r-1) := ⟨i.val-j.val-1,by dsimp [r]; omega⟩
  let b : Fin (r-1) := ⟨k.val-j.val-1,by dsimp [r]; omega⟩
  have ab : a ≤ b := by dsimp [a,b]; exact Nat.sub_le_sub_right (Nat.sub_le_sub_right ik _) _
  have chain := lll_squared_chain (lll_guarantee T ht) a b ab
  have pw : (2:ℝ)^(b.val-a.val) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by dsimp [b,a]; omega)
  have e := chain.trans (mul_le_mul_of_nonneg_right pw (sq_nonneg _))
  change ‖gs L a‖^2 ≤ 2^n*‖gs L b‖^2 at e
  rw [← gs_real,← gs_real] at e
  exact_mod_cast e

private theorem rounds_reduced {n} (A : RationalBasis n) (h : ValidInput A) {t : ℕ}
    (ht : t < n) : SizeReduced (rounds A (t+1)).out := by
  induction t with
  | zero =>
    rw [rounds_succ A ht,read_round]
    apply reduceSuffix_sizeReduced
    intro a b ab no
    exact False.elim (Nat.not_lt_zero _ no)
  | succ t ih =>
    let B := (rounds A (t+1)).out
    let j : Fin n := ⟨t+1,ht⟩
    let M := projected B j
    let U := (install M (selectCoeff M).out).out
    let C := liftSuffix B j U
    have hb := det_ne_zero_of_sameLattice (rounds_lattice A h.2 _ ht.le) h.2
    have fixed := (lift_columns B j U (install_unit_all M (selectCoeff M).out)).2.1
    rw [rounds_succ A ht,read_round]
    apply reduceSuffix_sizeReduced
    intro a b hab hb'
    change 2*|inner ℝ (toE (col C b)) (gs C a)| ≤ ‖gs C a‖^2
    rw [fixed b hb',gs_eq_of_prefix_fixed fixed a (lt_trans hab hb')]
    exact (ih (by omega)) a b hab

private theorem rounds_prefix_stable {n} (A : RationalBasis n) (h : ValidInput A)
    (j : Fin n) (s t : ℕ) (hj : j.val < s) (hst : s ≤ t) (ht : t ≤ n) :
    gs (rounds A t).out j = gs (rounds A s).out j := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have lt : t < n := by omega
    rw [rounds_succ A lt]
    have hb := det_ne_zero_of_sameLattice (rounds_lattice A h.2 _ lt.le) h.2
    exact (gs_eq_of_prefix_fixed (round_geometry _ hb ⟨t,lt⟩).2.1 j (show j.val < t from hj.trans_le hst)).trans (ih lt.le)

private theorem last_le_lambdaN {n} (B : RationalBasis n) (h : B.det ≠ 0) (j : Fin n)
    (last : j.val+1=n) : ‖gs B j‖ ≤ lambdaN B := by
  obtain ⟨s,rfl⟩ : ∃ s, n=s+1 := ⟨j.val,last.symm⟩
  have eq : j = Fin.last s := Fin.ext (by simp; omega)
  rw [eq]
  apply le_csInf (successive_radius_nonempty B (Matrix.linearIndependent_cols_of_det_ne_zero h))
  rintro x ⟨v,mem,ind,le⟩
  exact gs_last_le_independent_radius B v mem ind le

private theorem rounds_gs_bound {n} (A : RationalBasis n) (h : ValidInput A) {t : ℕ}
    (ht : t < n) (i : Fin n) :
    ‖gs (rounds A (t+1)).out i‖ ≤ (2:ℝ)^(n+1) * lambdaN A := by
  let R := (rounds A (t+1)).out
  by_cases small : i.val < t+1
  · rw [← rounds_prefix_stable A h i (t+1) n small ht le_rfl]
    apply (rounds_lengths A h.2 i).trans
    apply mul_le_mul_of_nonneg_right _ (lambdaN_nonneg A)
    change (2*(n+1) : ℕ) ≤ (2:ℝ)^(n+1)
    exact_mod_cast (by rw [pow_succ]; have := (Nat.lt_two_pow_self : n < 2^n); omega :
      2*(n+1) ≤ 2^(n+1))
  let j : Fin n := ⟨t,ht⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have il : i ≤ last := by change i.val ≤ n-1; omega
  have hb := det_ne_zero_of_sameLattice (rounds_lattice A h.2 t ht.le) h.2
  have e := round_tail_chain (rounds A t).out hb j i last (by (change t < i.val; omega)) il
  rw [← rounds_succ A ht] at e
  have sq : ‖gs R i‖^2 ≤ (2:ℝ)^n*‖gs R last‖^2 := by
    simpa only [gs_real,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr e
  have same := rounds_lattice A h.2 (t+1) ht
  have ll := last_le_lambdaN R (det_ne_zero_of_sameLattice same h.2) last (by dsimp [last]; omega)
  rw [lambdaN_eq_of_sameLattice same] at ll
  have pw : (2:ℝ)^n ≤ ((2:ℝ)^(n+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have bound := sq.trans (mul_le_mul pw (pow_le_pow_left₀ (norm_nonneg _) ll 2)
    (sq_nonneg _) (sq_nonneg _))
  change ‖gs R i‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (lambdaN_nonneg A))).mp
  simpa only [mul_pow] using bound

/-- GDD26 App. A.4: a single polynomial for the actual partially processed
bases, uniformly over all suffix rounds (before final size reduction). -/
theorem round_widths : ∃ C e : ℕ, ∀ {n} (A : RationalBasis n), ValidInput A →
    ∀ i ≤ n, width (rounds A i).out ≤ C*(width A)^e := by
  refine ⟨40,4,?_⟩
  intro n A h i hi
  let s := size A
  have ns : n ≤ s := Encoding.basis_dim_le_size A
  have sn : 1 ≤ s := h.1.trans ns
  have ws : s ≤ width A := by unfold width; dsimp [s]; omega
  have w4 : width A ≤ (width A)^4 := by
    simpa using (Nat.pow_le_pow_right (sn.trans ws) (by decide : 1 ≤ 4))
  cases i with
  | zero =>
    change width A ≤ _
    omega
  | succ t =>
    let B := (rounds A (t+1)).out
    have same := rounds_lattice A h.2 _ hi
    have mag (r j : Fin n) : |(B r j:ℝ)| ≤ (2:ℝ)^(6*s^1) := by
      have aux : (n:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast ns.trans (Nat.lt_two_pow_self : s < 2^s).le
      calc
        _ ≤ FasterSVP.GDD26.norm (col B j) := by
          simpa only [col] using (abs_coord_le_infNorm (col B j) r).trans (infNorm_le_euclidean _)
        _ ≤ n*((2:ℝ)^(n+1)*lambdaN A) :=
          sizeReduced_column_bound B (rounds_reduced A h hi) (mul_nonneg (by positivity) (lambdaN_nonneg A))
            (rounds_gs_bound A h hi) j
        _ ≤ (2:ℝ)^s * (2^(n+1)*2^(3*s)) := mul_le_mul aux
            (mul_le_mul_of_nonneg_left (lambdaN_le_two_pow_size A h.1 h.2) (by positivity))
            (mul_nonneg (by positivity) (lambdaN_nonneg A)) (by positivity)
        _ = (2:ℝ)^(s+(n+1)+3*s) := by simp only [pow_add,mul_assoc]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simp; omega)
    have cost := size_polynomial_of_sameLattice_entry_bound A B h.1 same 6 1 mag
    have cs : s^4 ≤ (width A)^4 := Nat.pow_le_pow_left ws 4
    change (n+n+size B+1) ≤ 40*(width A)^4
    change size B ≤ 29*s^4 at cost
    omega

private theorem conditionAt_columns {m d} (B : Mat m d) (h : FullColRank B) {U : Change d}
    (hu : IsUnit U.det) {r a : ℕ} (hr : r ≤ d) (mag : ColumnBound (applyChange B U) a) :
    ColumnBound (applyChange B (conditionAt B U r).out) (a+(2*d+1)) := by
  let C := applyChange B U
  let P := block C 0 r
  let V := prefixChange P
  let W := combine U (embed 0 V)
  let Y := applyChange B W
  have hc : FullColRank C := fullColRank_mul_intMatrix B h _ hu
  have hp : FullColRank P := block_rank C hc 0 _ (by omega)
  have hv : IsUnit V.det := prefixChange_unit P hp
  have hw : IsUnit W.det := combine_unit hu (embed_unit 0 (by omega) _ hv)
  have hy : FullColRank Y := fullColRank_mul_intMatrix B h W hw
  have ys : Y = applyChange C (embed 0 V) := change_combine _ _ _
  have sub : block Y 0 r = applyChange P V := by rw [ys]; exact block_embed C hc V hv (by omega)
  have basis : ColumnBound P a := by
    intro j
    rw [show P = _ from block_zero C hr]
    exact mag (j.castLE hr)
  rw [conditionAt_out,show a+(2*d+1)=a+d+d+1 by omega]
  apply tidy_from_gs
  intro j
  by_cases inside : j.val < r
  · let i : Fin r := ⟨j.val,inside⟩
    let D := reverseDual P
    let X := returnDual (install D (prefixAnswer D)).out
    have ux : IsUnit X.det := (returnDual_spec P hp _ (install_unit_all _ _)).1
    have low := lll_same_gs P hp X ux a basis i
    have eq : gsSq (applyChange P V) i = gsSq Y j := by
      rw [← sub]
      simpa only [Nat.zero_add] using block_gs Y hy (p := 0) (r := r) (by omega) i
    change ‖gs Y j‖ ≤ _
    rw [← norm_gs_of_height i j eq]
    rw [show applyChange P V = applyChange (applyChange P X) (lll (applyChange P X)).out from
      change_combine _ _ _]
    exact low.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have keep (t) (td : t ≤ d) (rt : r ≤ t) : Keeps C Y t td := by
      rw [ys]
      exact embed_keeps C _ hv td (Or.inr (by omega))
    have eq := keeps_gs hc hy j.isLt (keep _ j.isLt.le (by omega)) (keep _ j.isLt (by omega))
    simp only [gsAt,dite_eq_left j.isLt] at eq
    change ‖gs Y j‖ ≤ _
    rw [norm_gs_of_height j j eq]
    exact ((gs_le_column C hc j).trans (mag j)).trans (pow_le_pow_right₀ (by norm_num) (by omega))

private def conditionerExponent {α : Type} [CommSemiring α] (s : α) :=
  2*s+(2*s+1)+s*(2*s+1)

private theorem prefix_column_budget {m d} (B : Mat m d) (h : FullColRank B) (s : ℕ)
    (hs : width B ≤ s) (t : ℕ) : ColumnBound (applyChange B (conditionPrefix B t).out)
      (conditionerExponent s) := by
  let burn := 2*d+1
  let step := fun (V : Change d) (i : ℕ) => (conditionAt B V (i+1)).out
  have loop (L : List ℕ) (legal : ∀ i ∈ L, i < d) (U : Change d) (hu : IsUnit U.det)
      (a : ℕ) (mag : ColumnBound (applyChange B U) a) :
      ColumnBound (applyChange B (L.foldl step U)) (a+L.length*burn) := by
    induction L generalizing U a with
    | nil => simpa using mag
    | cons i l ih =>
      have lim := legal i (by simp)
      have stepbound := conditionAt_columns B h hu (show i+1 ≤ d from lim) mag
      have rest := ih (fun x hx => legal x (List.mem_cons_of_mem i hx)) (step U i)
        (conditionAt_unit B h hu lim) (a+burn) stepbound
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using rest
  let I := (List.range d).reverse.take t
  have il : I.length ≤ d := by simp [I]
  have legal : ∀ i ∈ I, i < d := fun i hi =>
    List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hi))
  have dim : d ≤ s := by unfold width at hs; omega
  have gs : ∀ j, ‖gs (applyChange B (lll B).out) j‖ ≤ (2:ℝ)^(2*s+d) := by
    intro j
    have e := lll_same_gs B h 1 (by simp) (2*s) (input_columns B s hs) j
    rwa [ArithmeticProof.initial_basis] at e
  have start := reduced_columns _ (lll_stops B h).2 _ gs
  have final := loop I legal _ (lll_unit B) _ start
  dsimp only [conditionPrefix,Bind.bind]
  rw [fold_out_eq]
  apply columnBound_mono final
  dsimp only [burn,conditionerExponent]
  have := Nat.mul_le_mul (il.trans dim) (show 2*d+1 ≤ 2*s+1 by omega)
  omega

/-- MV13 Lem. 5.1, ALNS20 §2.3. One polynomial for all prefix boundaries
of the actual conditioner. It bounds both the basis and the accumulated change. -/
theorem conditioning_widths : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
    ∀ t ≤ d, let U := (conditionPrefix B t).out
      width (intMatrixRat U) + width (applyChange B U) ≤ C*(width B)^e := by
  let p := changesSize Polynomial.X (conditionerExponent (Polynomial.X : Polynomial ℕ))
  obtain ⟨C,k,hp⟩ := polynomial_growth p
  refine ⟨C,k,?_⟩
  intro m d B _ h t _
  let s := width B
  have mag := prefix_column_budget B h s le_rfl t
  have bound := changed_widths B h (conditionPrefix B t).out le_rfl mag
  have poly := hp ⟨s,by dsimp [s,width]; omega⟩
  simp only [p,changesSize,conditionerExponent,coordinateSize,basisSize,productSize,inverseSize,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X] at poly
  dsimp only
  rw [Nat.add_comm]
  exact bound.trans poly

private theorem PrimitivePrice.weaken {s t u} (P : PrimitivePrice s t) (le : t ≤ u) : PrimitivePrice s u where
  room := P.room.trans le
  fee := P.fee.trans le
  mul A B ha hb := (P.mul A B ha hb).trans le
  complete z d w nz := (P.complete z d w nz).trans le
  lll B w h := (P.lll B w h).trans le
  block A p r h w i := (P.block A p r h w i).trans le
  revDual A h w := (P.revDual A h w).trans le
  retDual U hu w := (P.retDual U hu w).trans le
  embed p U d w := (P.embed p U d w).trans le
  coeff B z h w mag := (P.coeff B z h w mag).trans le
  change B U h w mag := (P.change B U h w mag).trans le

private structure SlidePrice (s t : ℕ) : Prop where
  primitive : PrimitivePrice s t
  slide : ∀ (o : Oracle) {m d} (B : Mat m d) (k : ℕ), width B ≤ s → FullColRank B →
    2 ≤ d-k → d-k ≤ k → ExactUpTo o k → Profile (shortVia o B k) o k t

private theorem slide_price : ∃ p : Polynomial ℕ, ∀ s, SlidePrice s (p.eval s) := by
  obtain ⟨p,base⟩ := primitive_price
  obtain ⟨C,e,slides⟩ := shortVia_profile
  refine ⟨p+Polynomial.C C*Polynomial.X^e,fun s => ?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  refine ⟨(base s).weaken (Nat.le_add_right ..),?_⟩
  intro o m d B k ws h hq hk ex
  apply (slides o B k h hq hk ex).weaken le_rfl
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ws e)).trans (Nat.le_add_left ..)

private theorem approx_digits {m d s t} (B : Mat m d) (hd : 0 < d) (h : FullColRank B)
    (price : PrimitivePrice s t) (ws : width B ≤ s) (z : Coeff d)
    (mag : FasterSVP.GDD26.norm (position B z) ≤ 32*((d:ℝ)+1)^3*lambda1 B) : zwidth z ≤ t := by
  have dim : d ≤ s := by dsimp [width] at ws; omega
  have de : (d:ℝ)+1 ≤ (2:ℝ)^s := by
    exact_mod_cast ((Nat.add_le_add_right dim 1).trans (Nat.lt_two_pow_self : s<2^s))
  have low : lambda1 B ≤ (2:ℝ)^(2*s) := (lambda_le_member B (col_mem_lattice B ⟨0,hd⟩) (h.ne_zero _)).trans
    (input_columns B s ws _)
  apply price.coeff B z h ws (mag.trans ?_)
  calc
    _ ≤ 32*((2:ℝ)^s)^3*(2:ℝ)^(2*s) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) de 3) (by norm_num)) low
      (lambda1_nonneg _) (by positivity)
    _ = (2:ℝ)^(5+s*3+2*s) := by rw [pow_add (2:ℝ) (5+s*3),pow_add (2:ℝ) 5,pow_mul (2:ℝ) s 3]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem condition_call {a : ℕ → ℕ} (sp : ∀ i, SlidePrice (a i) (a (i+1))) {m d r}
    (D : Mat m r) (hr : 0 < r) (rd : r ≤ d) (h : FullColRank D) (dw : width D ≤ a 3) :
    let call := if r<4 then query basicMV D else shortVia basicMV D (half r)
    call.out ≠ 0 ∧ zwidth call.out ≤ a 4 ∧ Profile call basicMV (max 3 (half d)) (a 5) := by
  have pr : Prices a := ⟨fun i => (sp i).primitive⟩
  obtain ⟨nz,mag⟩ := prefixAnswer_bound D hr h
  have zw : zwidth (prefixAnswer D) ≤ a 4 := approx_digits D hr h (pr.step 3) dw _ mag
  refine ⟨nz,zw,?_⟩
  by_cases small : r<4
  · rw [ite_eq_left small]
    have zlen : zwidth (basicMV D).out ≤ a 4 := by simpa only [prefixAnswer,ite_eq_left small,query] using zw
    have dlen := dw.trans (pr.grow (by decide : 3≤4))
    have fee := fee_mono (show width D+zwidth (basicMV D).out ≤ 16*(a 4+1) by omega)
    exact profile_query basicMV D hr (by omega) h ((Nat.add_le_add_right fee 1).trans (pr.step 4).fee)
      (dw.trans (pr.grow (by decide : 3≤5)))
  · rw [ite_eq_right small]
    apply ((sp 3).slide basicMV D (half r) dw h (by unfold half; omega)
      (by unfold half; omega) (basic_exact _)).weaken _ (pr.grow (by decide : 4≤5))
    unfold half
    omega

private theorem condition_at_budget {a : ℕ → ℕ} (sp : ∀ i, SlidePrice (a i) (a (i+1))) {m d r}
    (B : Mat m d) (h : FullColRank B) (U : Change d) (hu : IsUnit U.det) (hr : 0 < r) (rd : r ≤ d)
    (ws : width B ≤ a 0) (us : width (intMatrixRat U) ≤ a 0) :
    Profile (conditionAt B U r) basicMV (max 3 (half d)) (a 26) := by
  have pr : Prices a := ⟨fun i => (sp i).primitive⟩
  let C := applyChange B U
  let P := block C 0 r
  let D := reverseDual P
  let call := if r<4 then query basicMV D else shortVia basicMV D (half r)
  let z := call.out
  let W := (install D z).out
  let X := returnDual W
  let Y := applyChange P X
  let T := (lll Y).out
  let A := combine U (embed 0 (combine X T))
  let k := max 3 (half d)
  have dc : d ≤ a 0 := by dsimp [width] at ws; omega
  have cw : width C ≤ a 1 := (pr.step 0).mul _ _ ws us
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U hu
  have pw : width P ≤ a 2 := (pr.step 1).block C 0 r hc cw (by omega)
  have hp : FullColRank P := block_rank C hc 0 r (by omega)
  have dw : width D ≤ a 3 := (pr.step 2).revDual P hp pw
  have hd : FullColRank D := rev_rank P hp
  obtain ⟨nz,zw,cp⟩ := condition_call sp D hr rd hd dw
  have ins : LocalChange D (install D z) (a 15) :=
    install_budget (pr.shift 4) D hd hr z nz (dw.trans (pr.grow (by decide : 3≤4))) zw
  have wu := install_unit_all D z
  have xu := (returnDual_spec P hp W wu).1
  have xw : width (intMatrixRat X) ≤ a 16 := (pr.step 15).retDual W wu ins.change
  have yw : width Y ≤ a 17 := (pr.step 16).mul _ _ (pw.trans (pr.grow (by decide : 2≤16))) xw
  have hy : FullColRank Y := fullColRank_mul_intMatrix P hp X xu
  have ll : (lll Y).work+width (intMatrixRat T)+width (applyChange Y T) ≤ a 18 := (pr.step 17).lll Y yw hy
  have lp := profile_empty basicMV k (a 18) (lll_no_calls Y) (by omega)
  have xt : width (intMatrixRat (combine X T)) ≤ a 19 := price_combine (pr.step 18) _ _
    (xw.trans (pr.grow (by decide : 16≤18))) (by omega)
  have em := (pr.step 19).embed (d := d) 0 _ (dc.trans (pr.grow (by decide : 0≤19))) xt
  have aw : width (intMatrixRat A) ≤ a 21 := price_combine (pr.step 20) _ _
    (us.trans (pr.grow (by decide : 0≤20))) em
  have unit : IsUnit A.det := combine_unit hu (embed_unit 0 (by omega) _ (combine_unit xu (lll_unit Y)))
  have tidy : LocalChange B (C5.tidy B A) (a 25) :=
    tidy_budget (pr.shift 21) B h A unit (ws.trans (pr.grow (by decide : 0≤21))) aw
  let x := width B+width C+width P+width D+width (intMatrixRat U)
  let y := width Y+width (intMatrixRat W)+width (intMatrixRat X)
  have f1 : arithmeticFee x ≤ a 4 := pr.charge 3 (by
    dsimp only [x]
    have g := pr.grow (by decide : 0≤3); have g := pr.grow (by decide : 1≤3); have g := pr.grow (by decide : 2≤3)
    omega)
  have f2 : arithmeticFee y ≤ a 18 := pr.charge 17 (by
    dsimp only [y]
    have w := ins.change; change width (intMatrixRat W) ≤ a 15 at w
    have g := pr.grow (by decide : 15≤17); have g := pr.grow (by decide : 16≤17)
    omega)
  have tail : Profile (do
        let W ← install D z
        let X := returnDual W
        let Y := applyChange P X
        let _ ← arithmetic (width Y+width (intMatrixRat W)+width (intMatrixRat X)) ()
        let T ← lll Y
        C5.tidy B (combine U (embed 0 (combine X T)))) basicMV k (a 15+(arithmeticFee y+(a 18+a 25))) := by
    apply (profile_empty basicMV k _ ins.calls ins.work).bind
    apply (profile_arithmetic () basicMV k y).bind
    exact lp.bind (f := fun T => C5.tidy B (combine U (embed 0 (combine X T)))) (profile_empty _ _ _ tidy.calls tidy.work)
  have tr : Profile (conditionAt B U r) basicMV k (arithmeticFee x+(a 5+(a 15+(arithmeticFee y+(a 18+a 25))))) := by
    unfold conditionAt
    simp only [matRead]
    apply (profile_arithmetic () basicMV k x).bind
    have run := cp.bind (f := fun z => do
      let W ← install D z
      let X := returnDual W
      let Y := applyChange P X
      let _ ← arithmetic (width Y+width (intMatrixRat W)+width (intMatrixRat X)) ()
      let T ← lll Y
      C5.tidy B (combine U (embed 0 (combine X T)))) tail
    by_cases small : r<4 <;> simpa only [small,↓reduceIte,call,D,P,C] using run
  apply tr.weaken le_rfl
  have g := pr.grow (by decide : 4≤25); have g := pr.grow (by decide : 5≤25)
  have g := pr.grow (by decide : 15≤25); have g := pr.grow (by decide : 18≤25)
  have room : 16*(a 25+1) ≤ a 26 := (pr.step 25).room
  omega

private def conditionerSize {α : Type} [CommSemiring α] (s : α) := s+changesSize s (conditionerExponent s)+1

private theorem conditioner_account (p : Polynomial ℕ) (sp : ∀ s, SlidePrice s (p.eval s)) {m d}
    (B : Mat m d) (h : FullColRank B) :
    let s := width B
    Profile (conditioner B) basicMV (max 3 (half d)) ((s+1)*(iteratePrice p 26).eval (conditionerSize s)) := by
  let s := width B
  let b := conditionerExponent s
  let x := conditionerSize s
  let a := fun i => (iteratePrice p i).eval x
  have P (i) : SlidePrice (a i) (a (i+1)) := by
    change SlidePrice (a i) ((p.comp _).eval x)
    rw [Polynomial.eval_comp]
    exact sp _
  have pr : Prices a := ⟨fun i => (P i).primitive⟩
  have zero : a 0=x := Polynomial.eval_X
  have ws : width B ≤ a 0 := by rw [zero]; dsimp only [x,conditionerSize]; change s ≤ _; omega
  have dim : d ≤ s := by dsimp [s,width]; omega
  let k := max 3 (half d)
  let dx := 2*d+1
  let a₀ := 2*s+d+d+1
  let L := (List.range d).reverse.take d
  have gs (i : Fin d) : ‖gs (applyChange B (lll B).out) i‖ ≤ (2:ℝ)^(2*s+d) := by
    have e := lll_same_gs B h 1 (by simp) (2*s) (input_columns B _ le_rfl) i
    rwa [ArithmeticProof.initial_basis] at e
  have start : SlideState B (lll B).out a₀ := ⟨lll_unit B,reduced_columns _ (lll_stops B h).2 _ gs⟩
  have ld : L.length ≤ d := by simp [L]
  have fuel : a₀+L.length*dx ≤ b := by
    have mul := Nat.mul_le_mul (ld.trans dim) (show 2*d+1 ≤ 2*s+1 by omega)
    dsimp only [a₀,b,dx,conditionerExponent]; omega
  have fold := profile_fold L (fun U i => conditionAt B U (i+1)) (SlideState B) basicMV k dx b (a 26)
    (fun i hi U v st room => by
      have it := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hi))
      have cap := changed_widths B h U (s := s) le_rfl (columnBound_mono st.2 (show v ≤ b by omega))
      have uw : width (intMatrixRat U) ≤ a 0 := by rw [zero]; change _ ≤ s+changesSize s b+1; omega
      exact ⟨condition_at_budget P B h U st.1 (by omega) it ws uw,
        conditionAt_unit B h st.1 it,conditionAt_columns B h st.1 it st.2⟩) _ _ start fuel
  have bound : (lll B).work+width (intMatrixRat (lll B).out)+width (applyChange B (lll B).out) ≤ a 1 :=
    (pr.step 0).lll B ws h
  have init := profile_empty basicMV k (a 1) (lll_no_calls B) (by omega)
  apply (init.bind (f := fun U => L.foldlM (fun S i => conditionAt B S (i+1)) U) fold.1).weaken le_rfl
  have c := Nat.mul_le_mul_right (a 26) (ld.trans dim)
  have g := pr.grow (by decide : 1≤26)
  change a 1+L.length*a 26 ≤ (s+1)*a 26
  rw [Nat.add_mul,Nat.one_mul]; omega

/-- ALNS20 §2.3 and Thm. 3.3, MV13 Lem. 5.1. Only calls to the base kernel
are visible at this level, and their actual inputs have a uniform bit bound. -/
theorem conditioner_profile : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
    Profile (conditioner B) basicMV (max 3 (half d)) (C*(width B)^e) := by
  obtain ⟨p,sp⟩ := slide_price
  let X := (Polynomial.X : Polynomial ℕ)
  let price := (X+1)*((iteratePrice p 26).comp (conditionerSize X))
  obtain ⟨C,e,bound⟩ := polynomial_growth price
  refine ⟨C,e,?_⟩
  intro m d B _ h
  have b := bound ⟨width B,by dsimp [width]; omega⟩
  simp only [price,X,conditionerSize,conditionerExponent,changesSize,basisSize,coordinateSize,inverseSize,
    productSize,sizeArgument,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X] at b
  exact (conditioner_account p sp B h).weaken le_rfl b

/-- MV13 Lem. 5.1. Size-reducing after every committed prefix update gives
a single bound in the initial input size, uniform over the d prefixes. -/
theorem conditioner_bits : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
    width (intMatrixRat (conditioner B).out) + width (applyChange B (conditioner B).out) ≤
      C*(width B)^e := by
  obtain ⟨C,e,hw⟩ := conditioning_widths
  exact ⟨C,e,fun {_ d} B hd h => hw B hd h d le_rfl⟩

/-- GDD26 App. A.4 and ALNS20 Thm. 3.3, sum the fees of actual child calls. -/
theorem sum_queries (qs : List Query) (T : ℕ) (h : ∀ q ∈ qs, q.ops ≤ T) :
    (qs.map Query.ops).sum ≤ qs.length*T := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h q (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- GDD26 App. A.4, polynomial substitution across a single level of actual
calls. E is the dimension-only exponential available at this parent. -/
theorem profile_work {α} {r : Run α} {o : Oracle} {limit X K p C t b F E : ℕ}
    (profile : Profile r o limit (K*X^p)) (hb : 1 ≤ b) (hx : 1 ≤ X) (he : 1 ≤ E)
    (leaf : ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
      (o B).work ≤ C*b^d*(width B)^t) (ranks : b^limit ≤ F*E) :
    r.work ≤ K*(C*F*K^t+1)*E*X^(p+p*t) := by
  let M := C*(F*E)*(K*X^p)^t
  have child (q : Query) (hq : q ∈ r.calls) : q.ops ≤ M := by
    obtain ⟨pos,rank,full,sz,cost,_⟩ := profile.children q hq
    rw [cost]
    exact (leaf _ pos full).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hb rank).trans ranks))
      (Nat.pow_le_pow_left sz t))
  have total : r.work ≤ (K*X^p)*(M+1) := by
    calc
      r.work ≤ r.localOps + r.calls.length*M := Nat.add_le_add_left (sum_queries _ M child) _
      _ ≤ (r.localOps+r.calls.length)*(M+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ profile.admin
  have one : 1 ≤ E*X^(p*t) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  calc
    _ ≤ _ := total
    _ ≤ (K*X^p)*(M+E*X^(p*t)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left one _)
    _ = _ := by dsimp [M]; rw [mul_pow, ← pow_mul, pow_add]; ring

/-- MV13 Lem. 5.1, including integer ceil and the three direct low ranks. -/
theorem half_exp (d : ℕ) : 8^max 3 (half d) ≤ 512*4^d := by
  calc
    (8:ℕ)^max 3 (half d) = 2^(3*max 3 (half d)) := by rw [pow_mul]; rfl
    _ ≤ 2^(9+2*d) := Nat.pow_le_pow_right (by decide) (by unfold half; omega)
    _ = 512*4^d := by rw [pow_add, pow_mul]; rfl

/-- MV13 Lem. 5.1, substitute the slow half-rank kernel into the fast preprocessing run. -/
theorem conditioner_work : ∃ C e : ℕ, ∀ {m d} (B : Mat m d), 0 < d → FullColRank B →
    (conditioner B).work ≤ C*4^d*(width B)^e := by
  obtain ⟨A,p,hp⟩ := conditioner_profile
  obtain ⟨C,t,hc⟩ := basic_work
  refine ⟨A*(C*512*A^t+1),p+p*t,fun B hd h => ?_⟩
  exact profile_work (hp B hd h) (by decide : 1 ≤ 8) (by unfold width; omega)
    (Nat.one_le_pow _ _ (by decide)) hc (half_exp _)

/-- MV13 Thm. 5.4 and Cor. 5.5, compose preconditioning, bounded layers
and the final integral multiplication on exactly the preconditioned matrix. -/
theorem mv_work : KernelBound exactMV 4 := by
  obtain ⟨H,h,cap⟩ := conditioned_heights
  apply mapped_budget (fun B => conditioner B) (fun d => H*(d+1)^h) 4 (by decide)
    (fun B hB => conditioner_unit B hB) cap ?_ conditioner_work conditioner_bits
  refine ⟨H+1,h,fun d => ?_⟩
  have one : 1 ≤ (d+1)^h := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 4^d*(H*(d+1)^h+(d+1)^h) := Nat.mul_le_mul_left _ (Nat.add_le_add_left one _)
    _ = _ := by ring

private theorem blockLength_mono {r n : ℕ} (rn : r ≤ n) : blockLength r ≤ blockLength n :=
  Nat.ceil_mono (by gcongr : (2:ℚ)*r/3 ≤ 2*n/3)

private theorem select_profile {a : ℕ → ℕ} (sp : ∀ i, SlidePrice (a i) (a (i+1))) {m r n}
    (B : Mat m r) (h : FullColRank B) (hr : 0 < r) (rn : r ≤ n) (ws : width B ≤ a 1) :
    (selectCoeff B).out ≠ 0 ∧ zwidth (selectCoeff B).out ≤ a 2 ∧
    Profile (selectCoeff B) exactMV (max 63 (blockLength n)) (a 3) := by
  have pr : Prices a := ⟨fun i => (sp i).primitive⟩
  obtain ⟨nz,mag⟩ := selected_bound B hr h
  have zw : zwidth (selectCoeff B).out ≤ a 2 := by
    apply approx_digits B hr h (pr.step 1) ws _ (mag.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (lambda1_nonneg B)
    nlinarith [sq_nonneg (r:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
  refine ⟨nz,zw,?_⟩
  by_cases small : r<64
  · have eq : selectCoeff B = query exactMV B := ite_eq_left small
    rw [eq] at zw ⊢
    change zwidth (exactMV B).out ≤ a 2 at zw
    have w := ws.trans (pr.grow (by decide : 1≤2))
    have fee := fee_mono (show width B+zwidth (exactMV B).out ≤ 16*(a 2+1) by omega)
    exact profile_query exactMV B hr (by omega) h ((Nat.add_le_add_right fee 1).trans (pr.step 2).fee)
      (w.trans (pr.grow (by decide : 2≤3)))
  · have eq : selectCoeff B = shortVia exactMV B (blockLength r) := ite_eq_right small
    rw [eq]
    obtain ⟨l,u,_⟩ := block_range (by omega : 64 ≤ r)
    exact ((sp 1).slide exactMV B _ ws h l u (mv_exact _)).weaken
      ((blockLength_mono rn).trans (Nat.le_max_right ..)) (pr.grow (by decide))

private theorem round_profile {a : ℕ → ℕ} (sp : ∀ i, SlidePrice (a i) (a (i+1))) {n}
    (B : RationalBasis n) (h : B.det ≠ 0) (j : Fin n) (ws : width B ≤ a 0)
    (out : width (oneRound B j).out ≤ a 0) :
    Profile (oneRound B j) exactMV (max 63 (blockLength n)) (a 17) := by
  have pr : Prices a := ⟨fun i => (sp i).primitive⟩
  let M := projected B j
  let z := (selectCoeff M).out
  let U := (install M z).out
  let C := liftSuffix B j U
  let S := reduceSuffix C j.val
  let k := max 63 (blockLength n)
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero h
  have hd : 0 < n-j.val := by omega
  have n0 : n ≤ a 0 := by dsimp [width] at ws; omega
  have range : j.val+(n-j.val) ≤ n := by omega
  have eqM : M = block B j.val (n-j.val) := projected_block B j
  have mw : width M ≤ a 1 := by rw [eqM]; exact (pr.step 0).block B j.val _ rank ws range
  have hm : FullColRank M := by rw [eqM]; exact block_rank B rank j.val _ range
  obtain ⟨nz,zw,child⟩ := select_profile sp M hm hd (Nat.sub_le ..) mw
  have ins : LocalChange M (install M z) (a 13) := install_budget (pr.shift 2) M hm hd z nz
    (mw.trans (pr.grow (by decide : 1≤2))) zw
  have em : width (intMatrixRat (embed (d := n) j.val U)) ≤ a 14 :=
    (pr.step 13).embed _ U (n0.trans (pr.grow (by decide : 0≤13))) ins.change
  have cw : width C ≤ a 15 := (pr.step 14).mul _ _ (ws.trans (pr.grow (by decide : 0≤14))) em
  have result : (oneRound B j).out = S := read_round B j
  rw [result] at out
  let x := width B+width M
  let y := width B+width C+width S+width (intMatrixRat U)
  have f1 : arithmeticFee x ≤ a 2 := pr.charge 1 (by
    dsimp only [x]; have g := pr.grow (by decide : 0≤1); omega)
  have f2 : arithmeticFee y ≤ a 16 := pr.charge 15 (by
    have uw := ins.change; change width (intMatrixRat U) ≤ a 13 at uw
    dsimp only [y]; have g := pr.grow (by decide : 0≤15); have g := pr.grow (by decide : 13≤15); omega)
  have tr : Profile (oneRound B j) exactMV k (arithmeticFee x+(a 3+(a 13+(arithmeticFee y+0)))) := by
    unfold oneRound
    simp only [matRead]
    apply (profile_arithmetic () exactMV k x).bind
    apply child.bind
    apply (profile_empty exactMV k _ ins.calls ins.work).bind
    exact (profile_arithmetic () exactMV k y).bind (f := fun _ => pure S) (profile_pure _ _ _)
  apply tr.weaken le_rfl
  have g := pr.grow (by decide : 2≤16); have g := pr.grow (by decide : 3≤16)
  have g := pr.grow (by decide : 13≤16)
  have room : 16*(a 16+1) ≤ a 17 := (pr.step 16).room
  omega

private theorem terminal_width {a : ℕ → ℕ} (pr : Prices a) {n} (B : RationalBasis n) (h : B.det ≠ 0)
    (bs : width B ≤ a 0) : width (reduceSuffix B 0) ≤ a 2 := by
  let U := sizeReductionChange B 0
  let C := reduceSuffix B 0
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero h
  have n0 : n ≤ a 0 := by dsimp [width] at bs; omega
  have c := input_columns B (a 0) bs
  have mag : ColumnBound C (2*a 0+n+1) := reduced_columns C (reduceSuffix_sizeReduced B 0 (by intros; omega)) _
    (fun i => (reduceSuffix_gs B 0 i) ▸ ((gs_le_column B rank i).trans (c i)))
  have room : 16*(a 0+1) ≤ a 1 := (pr.step 0).room
  have out := (pr.step 1).change B U rank (bs.trans (pr.grow (by decide : 0≤1)))
    (columnBound_mono mag (by omega))
  exact (Nat.le_add_right _ _).trans out

private theorem outer_account (p : Polynomial ℕ) (sp : ∀ s, SlidePrice s (p.eval s))
    (K e : ℕ) (lengths : ∀ {n} (A : RationalBasis n), ValidInput A →
      ∀ i ≤ n, width (rounds A i).out ≤ K*(width A)^e) {n} (A : RationalBasis n) (valid : ValidInput A) :
    let s := width A
    Profile (runReduction A) exactMV (max 63 (blockLength n)) ((s+1)*(iteratePrice p 17).eval (s+K*s^e+1)+1) := by
  let s := width A
  let k := max 63 (blockLength n)
  let x := s+K*s^e+1
  let a := fun i => (iteratePrice p i).eval x
  have P (i) : SlidePrice (a i) (a (i+1)) := by
    change SlidePrice (a i) ((p.comp _).eval x)
    rw [Polynomial.eval_comp]; exact sp _
  have pr : Prices a := ⟨fun i => (P i).primitive⟩
  have zero : a 0=x := Polynomial.eval_X
  have dim : n ≤ s := by dsimp [s,width]; omega
  have ws (i) (hi : i ≤ n) : width (rounds A i).out ≤ a 0 := by
    rw [zero]
    have len : width (rounds A i).out ≤ K*s^e := lengths A valid i hi
    dsimp only [x]; omega
  have loop (i : ℕ) (hi : i ≤ n) : Profile (rounds A i) exactMV k (i*a 17+1) := by
    induction i with
    | zero => exact profile_empty _ _ _ rfl (by simp [rounds,paid,Run.work])
    | succ i ih =>
      have lt : i<n := by omega
      let B := (rounds A i).out
      let j : Fin n := ⟨i,lt⟩
      have hB := det_ne_zero_of_sameLattice (rounds_lattice A valid.2 i lt.le) valid.2
      have out : width (oneRound B j).out ≤ a 0 := by rw [← rounds_succ A lt]; exact ws _ hi
      have step := round_profile P B hB j (ws i lt.le) out
      have tr := (ih lt.le).bind (f := fun B => oneRound B j) step
      rw [rounds]
      simp only [dite_eq_left lt]
      apply tr.weaken le_rfl
      rw [Nat.succ_mul]; omega
  let B := (rounds A n).out
  let C := reduceSuffix B 0
  have old : width B ≤ a 0 := ws n le_rfl
  have last : width C ≤ a 2 := terminal_width pr B
    (det_ne_zero_of_sameLattice (rounds_lattice A valid.2 n le_rfl) valid.2) old
  have endFee : arithmeticFee (width B+width C) ≤ a 3 := pr.charge 2 (by
    have g := pr.grow (by decide : 0≤2); omega)
  have done : Profile (runReduction A) exactMV k ((n*a 17+1)+arithmeticFee (width B+width C)) := by
    unfold runReduction
    simp only [matRead]
    exact (loop n le_rfl).bind (f := fun B => arithmetic (width B+width (reduceSuffix B 0)) (reduceSuffix B 0))
      (profile_arithmetic C _ _ _)
  apply done.weaken le_rfl
  have mul := Nat.mul_le_mul_right (a 17) dim
  have f := endFee.trans (pr.grow (by decide : 3≤17))
  change _ ≤ (s+1)*a 17+1
  rw [Nat.add_mul,Nat.one_mul]; omega

/-- GDD26 App. A.4 and ALNS20 §3. Only outer slide queries (or a direct
small suffix) escape into this trace. Local fees include the terminal rounding. -/
theorem outer_profile : ∃ C e : ℕ, ∀ {n} (A : RationalBasis n), ValidInput A →
    Profile (runReduction A) exactMV (max 63 (blockLength n)) (C*(width A)^e) := by
  obtain ⟨p,sp⟩ := slide_price
  obtain ⟨K,e,len⟩ := round_widths
  let X := (Polynomial.X : Polynomial ℕ)
  let price := (X+1)*((iteratePrice p 17).comp (X+Polynomial.C K*X^e+1))+1
  obtain ⟨C,t,bound⟩ := polynomial_growth price
  refine ⟨C,t,?_⟩
  intro n A valid
  have b := bound ⟨width A,by dsimp [width]; omega⟩
  simp only [price,X,sizeArgument,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_X] at b
  exact (outer_account p sp K e len A valid).weaken le_rfl b

/-- ALNS20 §3 at two-thirds rank. The proof uses 4² ≤ 3³ and the explicit
constant absorbs both ceiling rounding and every direct rank below 64. -/
theorem outer_exp (n : ℕ) : 4^max 63 (blockLength n) ≤ 4^65*3^n := by
  have b : (blockLength n : ℚ) < 2*(n : ℚ)/3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have c : 3*blockLength n < 2*n+3 := by exact_mod_cast (by linarith : 3*(blockLength n : ℚ) < 2*n+3)
  calc
    (4:ℕ)^max 63 (blockLength n) ≤ 4^(65+2*(n/3)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^65 * 16^(n/3) := by rw [pow_add,pow_mul]; rfl
    _ ≤ 4^65 * 27^(n/3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 4^65 * 3^(3*(n/3)) := by rw [pow_mul]; rfl
    _ ≤ 4^65 * 3^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- GDD26 App. A.4, model charge for its own valid input, all ranks. -/
theorem own_input_cost : ∃ C e : ℕ, ∀ {n} (A : RationalBasis n), ValidInput A →
    reduction.cost A ≤ C*3^n*(width A)^e := by
  obtain ⟨K,p,hp⟩ := outer_profile
  obtain ⟨C,t,hc⟩ := mv_work
  refine ⟨K*(C*4^65*K^t+1),p+p*t,fun A valid => ?_⟩
  exact profile_work (hp A valid) (by decide : 1 ≤ 4) (by unfold width; omega)
    (Nat.one_le_pow _ _ (by decide)) hc (outer_exp _)

/-- GDD26 Alg. 2, encoded matrix input of a reachable C5 call.
Both rational words occur in the Gamma packet, also for a composite test pass. -/
theorem gamma_width (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1)
    (g : Gamma a.n) (hg : GammaAt a ell g) :
    width g.basis ≤ 2*a.n + 2*(2*a.n+1) + a.n*a.n*(4*payloadBits a+3)+1 := by
  have words := gammaWordsBound_holds a ell he g hg
  have mem (i j : Fin a.n) {z : ℤ} (h : z ∈ wordsQ (g.basis i j)) : z ∈ gammaWords g := by
    simp only [gammaWords,wordsB,wordsV,List.mem_cons,List.mem_append,List.mem_flatten,List.mem_ofFn]
    refine Or.inr (Or.inr (Or.inr ⟨_,⟨i,rfl⟩,?_⟩))
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩, h⟩
  have each (i j : Fin a.n) : (encRat (g.basis i j)).length ≤ 4*payloadBits a+3 := by
    have num := words _ (mem i j (by simp [wordsQ] : (g.basis i j).num ∈ _))
    have den := words _ (mem i j (by simp [wordsQ] : ((g.basis i j).den : ℤ) ∈ _))
    change (g.basis i j).num.natAbs.size ≤ _ at num
    change (g.basis i j).den.size ≤ _ at den
    rw [Encoding.encRat_length]
    omega
  have row (i : Fin a.n) := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  unfold width
  rw [Encoding.size_eq_sum, encNat_length, Nat.size_eq_bits_len]
  have dn : a.n.size ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith

/-- GDD26 Alg. 2 caller, a uniform polynomial in the *original* input size. -/
theorem gamma_width_poly : ∃ K p : ℕ, ∀ (a : Input) (ell : ℚ), ell ∈ scaleGrid a.B a.valid.1 →
    ∀ g, GammaAt a ell g → width g.basis ≤ K*a.X^p := by
  have n : Poly Input.X Input.n := Poly.argument.mono fun a => by unfold Input.X; omega
  have bits : Poly Input.X payloadBits := rootWidth_poly.mono fun a => by
    change _ ≤ 100*(a.n+a.S+payloadBits a+2)^6
    have adv : 1 ≤ a.n+a.S+payloadBits a+2 := by omega
    have pw := Nat.pow_le_pow_right adv (by decide : 1 ≤ 6)
    rw [pow_one] at pw
    omega
  let c := fun i => Poly.constant (X := Input.X) i
  have P := (((c 2).mul n).add Input.positive ((c 2).mul (((c 2).mul n).add Input.positive (c 1)))).add
    Input.positive ((n.mul n).mul (((c 4).mul bits).add Input.positive (c 3)))
  obtain ⟨K,p,h⟩ := P.add Input.positive (c 1)
  exact ⟨K,p,fun a ell he g hg => (gamma_width a ell he g hg).trans (h a)⟩

/-- Frozen Obligations.reductionCost, GDD26 Alg. 2 and App. A.4. -/
theorem reductionCost_holds (other : Image) :
    let image := withReduction other
    ReductionCost image.reduction := by
  obtain ⟨C,t,own⟩ := own_input_cost
  obtain ⟨K,p,incoming⟩ := gamma_width_poly
  refine ⟨C*K^t,p*t,fun a ell he g hg valid => ?_⟩
  calc
    _ ≤ C*3^a.n*(width g.basis)^t := own g.basis valid
    _ ≤ C*3^a.n*(K*a.X^p)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (incoming a ell he g hg) _)
    _ = _ := by unfold exponentialPolyBound Input.X; rw [mul_pow, ← pow_mul]; ring

end LinftySVP.Layered.Main.C5
