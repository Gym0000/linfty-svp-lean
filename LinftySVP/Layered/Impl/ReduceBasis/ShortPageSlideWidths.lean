import LinftySVP.Layered.Impl.ReduceBasis.ShortPageGramWidths

/-! The actual returned slide transform. The fuel retains its dimension
factor instead of replacing it by the encoding size. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private C5.ColumnBound C5.SlideState C5.SlideState.mono C5.move_columns
  C5.columnBound_mono C5.input_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.moveAt_unit C5.fold_out_eq C5.tour_result
  from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem sweep_state {m d k b} (o : Oracle) (B : Mat m d) (rank : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (U : Change d)
    (st : C5.SlideState B U b) :
    C5.SlideState B (primalSweep o B k U).out (b+(d+2)*(2*d+1)) := by
  let q := d-k
  let burn := 2*d+1
  let step := fun (V : Change d) (i : ℕ) => (moveAt o B V (q+i) (d-(q+i)) false).out
  have fold (L : List ℕ) (inside : ∀ i ∈ L, i < max (k-1) q-q+1)
      (V : Change d) (c : ℕ) (state : C5.SlideState B V c) :
      C5.SlideState B (L.foldl step V) (c+L.length*burn) := by
    induction L generalizing V c with
    | nil => simpa using state
    | cons i L ih =>
      have ii := inside i List.mem_cons_self
      have child : C5.SlideState B (step V i) (c+burn) :=
        ⟨C5.moveAt_unit o B V state.1 (by omega) false,
          C5.move_columns o B rank V state.1 state.2 _ _ (by omega) (by omega)
            (by dsimp [q] at *; omega) ex false⟩
      simpa only [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_assoc,
        Nat.add_comm burn] using (ih (fun i hi => inside i (List.mem_cons_of_mem _ hi)) (step V i) (c+burn) child)
  have first : C5.SlideState B (moveAt o B U 0 q false).out (b+burn) :=
    ⟨C5.moveAt_unit o B U st.1 (by dsimp [q]; omega) false,
      C5.move_columns o B rank U st.1 st.2 0 q (by dsimp [q]; omega)
        (by dsimp [q]; omega) hk ex false⟩
  let L := List.range (max (k-1) q-q+1)
  have len : L.length ≤ d+1 := by simp only [L,List.length_range,q]; omega
  have paid := Nat.mul_le_mul_right burn len
  have bound : b+burn+L.length*burn ≤ b+(d+2)*burn := by
    rw [show d+2=(d+1)+1 from rfl,Nat.succ_mul]
    omega
  have out : (primalSweep o B k U).out = L.foldl step (moveAt o B U 0 q false).out := by
    unfold primalSweep
    exact C5.fold_out_eq ..
  rw [out]
  exact C5.SlideState.mono (fold L (fun _ hit => List.mem_range.mp hit) _ (b+burn) first) bound

theorem tour_state {m d k b} (o : Oracle) (B : Mat m d) (rank : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (U : Change d)
    (st : C5.SlideState B U b) :
    C5.SlideState B (tour o B k U).out.2 (b+(d+3)*(2*d+1)) := by
  have first := sweep_state o B rank hq hk ex U st
  have next : C5.SlideState B (moveAt o B (primalSweep o B k U).out 1 (d-k) true).out
      ((b+(d+2)*(2*d+1))+(2*d+1)) :=
    ⟨C5.moveAt_unit o B _ first.1 (by omega) true,
      C5.move_columns o B rank _ first.1 first.2 _ _ (by omega) (by omega) hk ex true⟩
  have eq : (b+(d+2)*(2*d+1))+(2*d+1)=b+(d+3)*(2*d+1) := by ring
  rw [C5.tour_result]
  split
  · exact eq ▸ next
  · exact C5.SlideState.mono first (by nlinarith)

theorem loop_state {m d k b} (o : Oracle) (B : Mat m d) (rank : FullColRank B)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) (f : ℕ) (U : Change d)
    (st : C5.SlideState B U b) :
    C5.SlideState B (slideLoop o B k f U).out (b+f*((d+3)*(2*d+1))) := by
  induction f generalizing U b with
  | zero => simpa [slideLoop,paid] using st
  | succ f ih =>
    have next := tour_state o B rank hq hk ex U st
    rw [slideLoop]
    change C5.SlideState B
      ((if (tour o B k U).out.1 then slideLoop o B k f (tour o B k U).out.2
        else pure (tour o B k U).out.2) : Run (Change d)).out _
    split
    · have tail := ih (b := b+(d+3)*(2*d+1)) (tour o B k U).out.2 next
      have arith : (b+(d+3)*(2*d+1))+f*((d+3)*(2*d+1)) =
          b+(f+1)*((d+3)*(2*d+1)) := by ring
      exact arith ▸ tail
    · exact C5.SlideState.mono next
        (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos f)) b)

theorem slide_powers {m d k x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e)
    (hq : 2 ≤ d-k) (hk : d-k ≤ k) :
    let U := (slide (@exactMV) B k).out
    IsUnit U.det ∧ width (applyChange B U) ≤ x^(e+68) ∧
      width (intMatrixRat U) ≤ x^(e+68) := by
  intro U
  let f := (prefixVolume (denominator B) B (d-k)).num.natAbs.size+1
  obtain ⟨p,_,eq,cap⟩ := SlideVolume.prefixInteger B rank (Nat.sub_le d k)
  have fuel : f ≤ 6*width B*d+2 := by
    have bits := Nat.size_le.mpr (cap.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (6*width B*d))))
    dsimp [f]
    rw [eq,Rat.num_natCast,Int.natAbs_natCast]
    omega
  have start : C5.SlideState B 1 (2*width B) :=
    ⟨by simp,by rw [C5.ArithmeticProof.initial_basis]; exact C5.input_columns B _ le_rfl⟩
  have out : C5.SlideState B U (2*width B+f*((d+3)*(2*d+1))) :=
    loop_state (@exactMV) B rank hq hk (mv_exact k) f 1 start
  have bound : 2*width B+f*((d+3)*(2*d+1)) ≤ x^(e+20) := by
    calc
      _ ≤ 2*width B+(6*width B*d+2)*((d+3)*(2*d+1)) := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  have widths := C5.Widths.change_power hx B rank U hm hd wb (C5.columnBound_mono out.2 bound)
  exact ⟨out.1,by simpa only [Nat.max_eq_right (show e ≤ e+20 by omega),Nat.add_assoc] using widths⟩

theorem returned_widths {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let U := (slide (@exactMV) B (blockLength (a.n-j.val))).out
    IsUnit U.det ∧ width (applyChange B U) ≤ (C5.Widths.scale a)^530 ∧
      width (intMatrixRat U) ≤ (C5.Widths.scale a)^530 := by
  obtain ⟨hq,hk,_⟩ := block_range large
  exact slide_powers (C5.Widths.two a) _ (C5.Widths.projected_rank reach j)
    (C5.Widths.dimension a) ((Nat.sub_le ..).trans (C5.Widths.dimension a))
    (C5.Widths.projected_power reach j) hq hk

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
