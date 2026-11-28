import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourSizes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open C5.Widths
open private C5.SlideState C5.columnBound_mono C5.input_columns C5.move_columns C5.move_local_gs C5.reduced_columns
  from LinftySVP.Layered.Proofs.C5.Cost
open private C5.tidy_out C5.install_out C5.change_combine C5.moveAt_unit from LinftySVP.Layered.Proofs.C5.Slide

private theorem height_311 {x s d : ℕ} (hx : 2 ≤ x) (ws : s ≤ x^311) (hd : d ≤ x) :
    2*s+(6*s*d+2)*((d+3)*(2*d+1)) ≤ x^331 := by c5_matrix_bound hx

theorem moveInputWidths {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64≤a.n-j.val) (k : ℕ) (U : Change (a.n-j.val)) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let d := a.n-j.val
    let height := 2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))
    C5.SlideState B U height →
      width (applyChange B U) ≤ (scale a)^379 ∧ width (intMatrixRat U) ≤ (scale a)^379 := by
  intro B d height state
  let x := scale a
  have hx := two a
  have hm := dimension a
  have hd : d ≤ x := (Nat.sub_le ..).trans hm
  have wb : width B ≤ x^311 := tourProjectedWidth reach j large
  have rank : FullColRank B := projected_rank reach j
  obtain ⟨p,_,eq,cap⟩ := SlideVolume.prefixInteger B rank (Nat.sub_le d k)
  have hf : SlideInner.bitsOfVolume B k+1 ≤ 6*width B*d+2 := by
    change p ≤ 2^(6*width B*d) at cap
    have size : p.size ≤ 6*width B*d+1 := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
    unfold SlideInner.bitsOfVolume; rw [eq,Rat.num_natCast,Int.natAbs_natCast]; omega
  have cost : height ≤ x^331 := by
    calc
      _ ≤ 2*width B+(6*width B*d+2)*((d+3)*(2*d+1)) := by dsimp only [height]; gcongr
      _ ≤ _ := height_311 hx wb hd
  exact change_power (i := 311) (j := 331) hx B rank U hm hd wb (C5.columnBound_mono state.2 cost)

attribute [local irreducible] C5.primal C5.dualMove C5.tidy C5.install C5.exactMV C5.lll

theorem subChange_power {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B) (pos : 0<d)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) (dual : Bool) :
    width (intMatrixRat (SlideMove.subRun (@exactMV) B dual).out) ≤ x^(e+60) := by
  let r := SlideMove.subRun (@exactMV) B dual
  have reduced (Z : Change d) : SizeReduced (applyChange B (C5.tidy B Z).out) := by
    have eq : applyChange B (C5.tidy B Z).out=reduceSuffix (applyChange B Z) 0 := by
      rw [C5.tidy_out,C5.change_combine]; rfl
    rw [eq]; exact reduceSuffix_sizeReduced (applyChange B Z) 0 (by intros; omega)
  have red : SizeReduced (applyChange B r.out) := by
    cases dual with
    | true =>
      change SizeReduced (applyChange B (C5.dualMove (@exactMV) B).out)
      rw [SlideDualMove.model]; exact reduced _
    | false =>
      change SizeReduced (applyChange B (C5.primal (@exactMV) B).out)
      rw [show (C5.primal (@exactMV) B).out=(C5.install B (exactMV B).out).out from by simp only [C5.primal,Bind.bind,C5.query],C5.install_out]
      exact reduced _
  have gs := C5.move_local_gs (@exactMV) B rank pos le_rfl (mv_exact d) (C5.input_columns B _ le_rfl) dual
  have bound : 2*width B+d+d+1 ≤ x^(e+12) := by c5_matrix_bound hx
  have result := (change_power hx B rank r.out hm hd wb (C5.columnBound_mono (C5.reduced_columns (applyChange B r.out) red (2*width B+d) gs) bound)).2
  simpa only [Nat.max_eq_right (show e≤e+12 by omega),Nat.add_assoc] using result

/-- The output of the outer tidy is also the actual move output. Its column
bound is charged to this move even when the tour later discards it. -/
theorem moveOutputWidth {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64≤a.n-j.val) (k : ℕ) (U : Change (a.n-j.val)) (i r : ℕ)
    (dual : Bool) (inside : i+r ≤ a.n-j.val) (pos : 0<r) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let d := a.n-j.val
    let height := 2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))
    C5.SlideState B U height → width (intMatrixRat (moveAt (@exactMV) B U i r dual).out) ≤ (scale a)^385 := by
  intro B d height state
  let x := scale a
  have hx : 2≤x := two a
  have wb : width B ≤ x^311 := tourProjectedWidth reach j large
  have hd : d≤x := (Nat.sub_le ..).trans (dimension a)
  have rank := projected_rank reach j
  have st := C5.move_columns (@exactMV) B rank U state.1 state.2 i r inside pos le_rfl (mv_exact r) dual
  obtain ⟨c,_,eq,cap⟩ := SlideVolume.prefixInteger B rank (Nat.sub_le d k)
  have count : SlideInner.bitsOfVolume B k+1 ≤ 6*width B*d+2 := by
    change c ≤ 2^(6*width B*d) at cap
    have sz := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
    unfold SlideInner.bitsOfVolume; rw [eq,Rat.num_natCast,Int.natAbs_natCast]; omega
  have old : height ≤ x^331 := by
    apply le_trans (b := 2*width B+(6*width B*d+2)*((d+3)*(2*d+1)))
    · dsimp only [height]; gcongr
    · exact height_311 hx wb hd
  have growth : height+(2*d+1) ≤ x^337 := by
    calc
      _ ≤ x^331+(2*x+1) := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  exact (change_power (i := 311) (j := 337) hx B rank _ (dimension a) hd wb (C5.columnBound_mono st growth)).2

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
