import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedScalarWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPointMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterPrice
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedGramWidths

/-! Physical operand allowances for reading all numerator and denominator
digits, accumulating encoding length, and debiting the arithmetic ledger. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MatrixMeter Preprocessing
open private UniformPrepared.shapeArgs from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBasisMeter
open private UniformPrepared.billArgs from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
open private UniformPrepared.pointArgs UniformPrepared.subtotal UniformPrepared.digitTerm UniformPrepared.pointAdd
  from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPointMeter
set_option linter.unusedSimpArgs false

theorem prefSum_bounds {n} (f : Fin n → ℤ) (hf : ∀ i, 0≤f i) (k : ℕ) :
    0≤LLL.prefSum f k ∧ LLL.prefSum f k ≤ ∑ i, f i :=
  ⟨Finset.sum_nonneg (fun i _ => hf i),Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)⟩

theorem bits_int_of_le {z : ℤ} {n : ℕ} (lo : 0≤z) (hi : z≤(n:ℤ)) : bits z≤n := by
  apply (Nat.size_le_size (show z.natAbs ≤ n by omega)).trans
  exact UniformVEnumIn.size_le_self n

private theorem cellStart_width {m d} (B : Mat m d) (i : Fin m) (j : ℕ) : bits (cellStart B i j) ≤ 2*width B := by
  have non (a : Fin m) (b : Fin d) : 0 ≤ cellBill (B a b) := Int.natCast_nonneg _
  have row (a : Fin m) : 0≤rowSum B a := Finset.sum_nonneg (fun b _ => non a b)
  have R := prefSum_bounds (rowSum B) row i.val
  have C := prefSum_bounds (fun b => cellBill (B i b)) (non i) j
  have bound := MV.width_formula B
  change ((width B:ℕ):ℤ)=(LLL.shape m d:ℤ)+∑ a, rowSum B a at bound
  have single := Finset.single_le_sum (s:=Finset.univ) (fun a _ => row a) (Finset.mem_univ i)
  apply bits_int_of_le
  · dsimp [cellStart,rowStart]; omega
  · dsimp [cellStart,rowStart]; push_cast; have partialRow : LLL.prefSum (fun b => cellBill (B i b)) j ≤ rowSum B i := C.2
    omega

private theorem cellMeter_le (q : ℚ) (c : ℤ) {W} (one : 2≤W) (value : Rational.Width q W) (counter : bits c≤W) :
    cellWords q c ≤ 2*W+4 := by
  have raw := scalar_image_width (Layered.block addOps) (addArgs q c) (W:=W) (by omega) (by
    simp only [addArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(UniformVEnumIn.size_le_self _).trans value.num, (UniformVEnumIn.size_le_self _).trans value.den,
      counter, one⟩)
  change (scalarTrace _ _).2.width ≤ W+1+1+1+1 at raw
  change max (max 2 _) (scalarTrace _ _).2.width ≤ _
  have := wq_le_twice value
  omega

theorem basisMeterWords_le {m d} (B : Mat m d) : basisMeterWords B ≤ 4*width B+12 := by
  let W := width B
  have mW : m≤W := UniformVEnumIn.m_le_width B
  have dW : d≤W := UniformVEnumIn.d_le_width B
  have sz (a : ℕ) := UniformVEnumIn.size_le_self a
  have raw := scalar_image_width (Layered.block SlideMemory.shapeOps) (UniformPrepared.shapeArgs m d)
    (W:=W+2) (by omega) (by
      simp only [UniformPrepared.shapeArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨(sz m.size).trans ((sz m).trans (by omega)), (sz d.size).trans ((sz d).trans (by omega)),
        (sz m).trans (by omega), (sz d).trans (by omega)⟩)
  change _ ≤ max (W+2+1+1+1+1) (bits (3:ℤ))+1 at raw
  have cell : allCellWords B ≤ 4*W+12 := by
    apply Finset.sup_le
    rintro ⟨i,j⟩ _
    have word := SlideArrayCost.widthAt B i j (Nat.le_add_right W (W+2))
    apply (cellMeter_le _ _ (W:=W+(W+2)) (by omega) word ((cellStart_width B i j).trans (by dsimp [W]; omega))).trans
    omega
  change max (max 2 (max m.size d.size)) (max (scalarTrace _ _).2.width (allCellWords B)) ≤ 4*W+12
  have three : bits (3:ℤ)=2 := rfl
  have := sz m; have := sz d
  omega

theorem pointMeterWords_le {m} (x : Point m) : pointMeterWords x ≤ pwidth x+m+5 := by
  let W := pwidth x
  have one : 1≤W := Nat.le_add_right ..
  have non (i : Fin m) : 0≤UniformPrepared.digitTerm x i := by unfold UniformPrepared.digitTerm; positivity
  have full : (W:ℤ)=1+∑ i,UniformPrepared.digitTerm x i := by simp [W,pwidth,UniformPrepared.digitTerm]
  have all (i : Fin m) : blockWords UniformPrepared.pointAdd (UniformPrepared.pointArgs x i) ≤ W+3 := by
    have word := MV.point_word x i (le_refl W)
    have pref := prefSum_bounds _ non i.val
    have cnt : bits (UniformPrepared.subtotal x i.val) ≤ W :=
      bits_int_of_le (by dsimp [UniformPrepared.subtotal]; omega) (by dsimp [UniformPrepared.subtotal]; omega)
    exact scalar_image_width _ _ one (by
      simp only [UniformPrepared.pointArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨one, (UniformVEnumIn.size_le_self _).trans word.num, (UniformVEnumIn.size_le_self _).trans word.den,
        cnt⟩)
  have mx := Finset.sup_le (s:=Finset.univ) (fun i _ => all i)
  change max (max 2 m.size) (max W _) ≤ W+m+5
  have := UniformVEnumIn.size_le_self m
  omega

theorem billBudget_width_le (n ops pk : ℕ) {W} (literal : 7≤W) (nw : n.size≤W)
    (ow : ops.size≤W) (pw : pk.size≤W) : (billBudget n ops pk).width ≤ 16*(W+1)+3 := by
  have raw := scalar_image_width MV.charge (UniformPrepared.billArgs n ops pk) (W:=W) (by omega) (by
    simp only [UniformPrepared.billArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Nat.zero_le _, (by decide : bits (2:ℤ)≤7).trans literal, nw, ow, pw⟩)
  change _ ≤ max (2*max (2*(2*(2*(W+1)))) (bits (64:ℤ))+1+1+1)
    (2*max (2*(2*(2*(W+1)))) (bits (64:ℤ))+1+1) at raw
  have lit : bits (64:ℤ)=7 := rfl
  change (scalarTrace _ _).2.width ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
