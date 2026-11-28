import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFuelV6
import LinftySVP.Layered.Impl.ReduceBasis.Kern3ConditionBank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26 Kern Kern2 Kern3
open private C5.matrix_entries_width C5.denominator_le_bits from LinftySVP.Layered.Proofs.C5.Cost
open private LLLCache.broad from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

private theorem empty_width {m x} (A : Mat m 0) (hx : 2≤x) (hm : m≤x) : width A ≤ x^6 := by
  have bound := C5.matrix_entries_width (b := 0) (Nat.zero_le x) A hm (fun _ j => j.elim0)
  simp only [Nat.mul_zero,Nat.add_zero] at bound
  apply bound.trans
  c5_matrix_bound hx

private theorem empty_operands {m x X} (A : Mat m 0) (hx : 2≤x) (hm : m≤x) (wide : x^304≤X) :
    Kern.Widths m (SlideSizeBounds.dataWidth A) X := by
  have wb := empty_width A hx hm
  let W := SlideSizeBounds.dataWidth A
  have data : W ≤ x^60 := by
    dsimp only [W,SlideSizeBounds.dataWidth,SlideSizeBounds.limit,SlideSizeBounds.increase,
      SlideGramSize.gramWidth,SlideGramSize.residualWidth,SlideVolume.volumeWidth]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    generalize width A = v at wb ⊢
    c5_matrix_bound hx
  have pos : 1≤W := by
    dsimp only [W,SlideSizeBounds.dataWidth,SlideGramSize.gramWidth]
    omega
  exact ⟨pos,(raise hx data (by decide)).trans wide,
    (show 2*W+1≤x^304 by c5_matrix_bound hx).trans wide,
    (show 1+m*(2*W+1)≤x^304 by c5_matrix_bound hx).trans wide,
    (show 3*W+2≤x^304 by c5_matrix_bound hx).trans wide⟩

private theorem empty_initial {m x} (B : Mat m 0) (hx : 2≤x) (hm : m≤x) (rank : FullColRank B) :
    LLL.initialWidth B ≤ x^8 := by
  have fuel := C5.Widths.fuel_explicit B rank
  simp only [Nat.mul_zero,Nat.zero_add] at fuel
  unfold LLL.initialFuel at fuel
  have small : (lllPotential (denominator B) B).num.natAbs.size ≤ 1 := by omega
  unfold LLL.initialWidth
  exact (Nat.add_le_add (empty_width B hx hm) small).trans (by c5_matrix_bound hx)

private theorem empty_start {m x} (w : Window) (B : Mat m 0) (p : ℕ) (hx : 2≤x) (hm : m≤x)
    (rank : FullColRank B) (top : requiredTop p B ≤ w.hi) (wide : x^304≤(w.env 0).width) :
    StartWidths w.hi (w.env 0).width p m 0 B := by
  have wb := empty_width B hx hm
  have ini := empty_initial B hx hm rank
  obtain ⟨addr,fuel⟩ := max_le_iff.mp top
  have den : (denominator B).size ≤ width B := Nat.size_le.mpr
    ((C5.denominator_le_bits B).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold C5.width; omega)))
  have prod : 2*SlideLLL.potentialWidth B+1 ≤ x^304 := by
    dsimp only [SlideLLL.potentialWidth,SlideVolume.volumeWidth,Nat.mul_zero,Nat.zero_add]
    generalize width B = v at wb ⊢
    c5_matrix_bound hx
  have fee : 1+arithmeticFee (LLL.initialWidth B) ≤ x^304 := by
    unfold arithmeticFee
    generalize LLL.initialWidth B = v at ini ⊢
    c5_matrix_bound hx
  have sz (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨addr,Kern.window_bits w,rows_le_top addr,fuel,(SlideSizeBounds.sizeOperands B rank 0).gram,
    empty_operands B hx hm wide,(den.trans (raise hx wb (by decide))).trans wide,potentialWidths_of_rank B rank,
    prod.trans wide,((sz _).trans (raise hx ini (by decide))).trans wide,((sz _).trans fee).trans wide⟩

private theorem empty_ledger {m f} {B A : Mat m 0} {U : Change 0} {ops pk}
    (v : Visit B f A U ops pk) : ops=arithmeticFee (LLL.initialWidth B) ∧ pk=LLL.initialWidth B := by
  cases v with
  | start => exact ⟨rfl,rfl⟩
  | @swap _ _ _ _ _ i _ _ _ => exact i.elim0

private theorem empty_visits {m x X} (B : Mat m 0) (hx : 2≤x) (hm : m≤x)
    (rank : FullColRank B) (wide : x^304≤X) : VisitBounds X B := by
  intro n A U ops pk v
  have choose : ChooseWidths X A :=
    ⟨(SlideSizeBounds.sizeOperands _ (Subsingleton.elim B (reduceSuffix A 0) ▸ rank) 0).gram,empty_operands _ hx hm wide,by
      simpa only [BadPair.rows,List.finRange_zero,List.filterMap_nil,LLLCache.broad,List.map_nil,
        List.foldr_nil,Nat.mul_zero,Nat.zero_add] using ((show 5≤x^304 by c5_matrix_bound hx).trans wide)⟩
  obtain ⟨rfl,rfl⟩ := empty_ledger v
  let z := LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)
  have full : z ≤ x^10 := by
    have c := empty_width (reduceSuffix A 0) hx hm
    have v := empty_width (intMatrixRat (LLL.updated A U)) hx (Nat.zero_le x)
    dsimp only [z,LLL.chargeWidth]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (empty_width B hx hm) (empty_width A hx hm)) c) v).trans
      (show x^6+x^6+x^6+x^6 ≤ x^10 by c5_matrix_bound hx)
  have ini := empty_initial B hx hm rank
  have pay : arithmeticFee (LLL.initialWidth B)+1+arithmeticFee z ≤ x^304 := by
    unfold arithmeticFee
    generalize LLL.initialWidth B = v at ini ⊢
    c5_matrix_bound hx
  have iniX := (raise hx ini (show 8≤304 by decide)).trans wide
  have zX := (raise hx full (show 10≤304 by decide)).trans wide
  have num {i : ℕ} (h : i≤X) : bits (i:ℤ) ≤ X :=
    Kern.bits_nat ((show i.size ≤ i from Nat.size_le.mpr Nat.lt_two_pow_self).trans h)
  refine ⟨choose,SlideSizeBounds.dataWidth A,1,fun _ j => j.elim0,fun _ j => j.elim0,
    fun i => i.elim0,num zX,empty_operands A hx hm wide,SlideSizeBounds.sizeOperands A (Subsingleton.elim B A ▸ rank) 0,
    fun i => i.elim0,fun i => i.elim0,by omega,num (pay.trans wide),num iniX,?_⟩
  exact Kern.bits_neg_le (T := X) (abs_le.mpr ⟨by change -(X:ℤ) ≤ (z:ℤ)-LLL.initialWidth B; omega,
    by change (z:ℤ)-LLL.initialWidth B ≤ X; omega⟩) (Nat.size_le.mpr Nat.lt_two_pow_self)

/-- On the final rank-one visit the install subcall still executes arrayCode.
Its row scans, cache descriptors and ledgers fit the parent reservation. -/
theorem install_zero_lll_in_reserve {m d} (p : ℕ) (B : Mat m d) (hp : 257<p)
    (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) (one : d-j=1)
    (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let q := SlideInstall.bufferStart (visitNode p B (j+1)+96) m (d-j)
    Kern3.BankArrayRule w q (visitInstallTail B j) := by
  intro q
  let A := visitInstallTail B j
  have hq : 257<q := by
    have start := (visitLayouts_ok B (p+2*m*d) (j+1) (by omega)).cursor
    change p+2*m*d+96+2*(d*d) ≤ visitNode p B (j+1) at start
    dsimp only [q,SlideInstall.bufferStart]; omega
  let x := m+d+2
  have wide : x^304 ≤ (w.env 0).width := by
    have res := fit.2
    change x^304*(width B+2)+addressBits (reserveTop p B)+2 ≤ _ at res
    have := Nat.le_mul_of_pos_right (x^304) (by omega : 0<width B+2)
    omega
  have go {r} (C : Mat m r) (zero : r=0) (rk : FullColRank C) (room : requiredTop q C ≤ w.hi) :
      Kern3.BankArrayRule w q C := by
    subst r
    have hx : 2≤x := by dsimp [x]; omega
    have hm : m≤x := by dsimp [x]; omega
    exact Kern3.conditionBank_of_array _ hq (Kern3.lllRegsP_any w C q hq (SlideLLL.numerical hq C rk)
      (empty_start w C q hx hm rk room wide) (empty_visits C hx hm rk wide))
  exact go A (by omega) ((visit_lll_ranks B ad hj).1) ((reserve_visit_required p B ad hp hj).1.trans fit.1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
