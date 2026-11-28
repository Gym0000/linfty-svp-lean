import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths SlideGramSize Preprocessing FasterSVP.GDD26
open FasterSVP.GDD26.A4Math
open private C5.ArithmeticProof.block_projection C5.ArithmeticProof.leading C5.ArithmeticProof.intervalCols
  from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.SlideState C5.matrix_entries_width C5.col_entry_abs from LinftySVP.Layered.Proofs.C5.Cost
open private records from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

/-- Extra scalar fuel is reused at all LLL sites within the same short call. -/
def shortCells₂ (m d W : ℕ) :=
  max (shortCells m d W) ((m+d+2)^96*(W+2))

/-- Project with the common denominator of the *whole* visited lattice basis. -/
theorem short_block_common {m d x s} (B : Mat m d) (rank : FullColRank B) (base : Common B s)
    (hx : 8 ≤ x) (ms : m ≤ x) (ds : d ≤ x) (xs : x ≤ s) (i r : ℕ) (inside : i+r ≤ d) :
    Common (C5.block B i r) (x^4*s) := by
  let F := C5.ArithmeticProof.leading B i (by omega)
  let J := C5.ArithmeticProof.intervalCols B i r inside
  have f : Common F s := base.select id (Fin.castLE (by omega))
  have j : Common J s := base.select id (fun t => ⟨i+t.val,by omega⟩)
  have c := ((Common.one m).sub ((f.mul (f.transpose.mul f).inv).mul f.transpose)).mul j
  rw [C5.ArithmeticProof.block_projection B rank i r inside]
  apply c.mono
  have ix : i ≤ x := by omega
  calc
    _ ≤ 1+(s+inverseWidth x (s+s+x)+x+s+x)+1+s+x := by unfold inverseWidth; gcongr
    _ ≤ x^4*s := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le xs
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
      unfold inverseWidth
      ring_nf
      omega

theorem short_reverse_common {m d x s} (B : Mat m d) (rank : FullColRank B) (base : Common B s)
    (hx : 8 ≤ x) (ms : m ≤ x) (ds : d ≤ x) (xs : x ≤ s) :
    Common (reverseDual B) (x^4*s) := by
  have c := base.mul (base.transpose.mul base).inv
  rw [←dual_formula B rank] at c
  have eq : reverseDual B=(C5.dual B).submatrix id Fin.rev := by ext i j; simp [reverseDual,tabulate_eq]
  rw [eq]
  apply (c.select id Fin.rev).mono
  calc
    _ ≤ s+inverseWidth x (s+s+x)+x := by unfold inverseWidth; gcongr
    _ ≤ x^4*s := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le xs
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
      unfold inverseWidth
      ring_nf
      omega

theorem short_common_width {m d x s} {B : Mat m d} (c : Common B s) (hx : 8≤x)
    (hm : m ≤ x) (hd : d ≤ x) (xs : x ≤ s) : width B ≤ x^4*s := by
  apply (C5.matrix_entries_width hd B hm c.entry).trans
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le xs
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
  ring_nf
  omega

theorem shortBlockWidths {m d i r} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (U : Change d) (state : C5.SlideState D U
      (2*width D+(SlideInner.bitsOfVolume D (half d)+1)*((d+3)*(2*d+1)))) (inside : i+r≤d) :
    let x := m+d+2
    let M := C5.block (applyChange D U) i r
    width M ≤ x^13*(width D+2) ∧ width (reverseDual M) ≤ x^17*(width D+2) := by
  intro x M
  let W := width D
  let b := x^5*(W+2)
  obtain ⟨hx,wx⟩ : 8≤x ∧ x≤W+2 := shortScaleBounds D large ad
  have hm : m≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  have grow (a : ℕ) : x ≤ x^a*(W+2) :=
    wx.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have rank := fullColRank_mul_intMatrix D ad.independent U state.1
  let C := applyChange D U
  have h := C5.Widths.lattice_common D C (fun j => lattice_mul_intMatrix_subset D U (col_mem_lattice C j))
    (fun a j => (C5.col_entry_abs C a j).trans (state.2 j))
  have rounds : SlideInner.bitsOfVolume D (half d)+1 ≤ 6*W*d+2 := short_rounds_bound D ad
  have total : SlideInner.bitsOfVolume D (half d)+1 ≤ 6*W*x+2 :=
    rounds.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
  have cur : Common C b := by
    apply h.mono
    calc
      _ ≤ W+(2*W+(6*W*x+2)*((x+3)*(2*x+1))) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul total (by gcongr)) _) _
      _ ≤ b := by
        dsimp only [b]
        obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le hx
        rw [eq]
        ring_nf
        omega
  have cut := short_block_common C rank cur hx hm hd (grow 5) i r inside
  have hr : r≤x := by omega
  have e₉ : x^4*b = x^9*(W+2) := by dsimp only [b]; rw [←Nat.mul_assoc,←pow_add]
  rw [e₉] at cut
  constructor
  · simpa only [←Nat.mul_assoc,←pow_add] using short_common_width cut hx hm hr (grow 9)
  · have rev := short_reverse_common _ (block_rank C rank i r inside) cut hx hm hr (grow 9)
    rw [←Nat.mul_assoc,←pow_add] at rev
    simpa only [←Nat.mul_assoc,←pow_add] using short_common_width rev hx hm hr (grow 13)

theorem shortWidthPower {x W e k n : ℕ} (hx : 2≤x) (wd : W≤x^e) (bound : n≤x^k*(W+2)) :
    n ≤ x^(e+3+k) := by
  have pad : W+2 ≤ x^(e+3) := (Nat.add_le_add_right wd 2).trans (by c5_matrix_bound hx)
  simpa only [show e+3+k=k+(e+3) by omega,pow_add] using bound.trans (Nat.mul_le_mul_left (x^k) pad)

/-- A single dimension/word estimate for all recorded primal, reversed dual and
final basic inputs, including those from a candidate which is later discarded. -/
theorem short_visited_width {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    width q.basis ≤ (m+d+2)^17*(width D+2) := by
  obtain ⟨U,i,r,side,state,inside,rfl⟩ := records D large ad q hit
  obtain ⟨direct,dual⟩ := shortBlockWidths D large ad U state inside
  cases side with
  | false => exact direct.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 13≤17)))
  | true => exact dual

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
