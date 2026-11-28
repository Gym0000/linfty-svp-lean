import LinftySVP.Layered.Proofs.C5.WorkBitsMoves

/-! All proposed moves in all tours use the same column bound for this
incoming basis. The number of moves multiplies a single per-move budget. -/
namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open private slideExponent slideFuelBound SlideState TourPrice TourPrice.mk slide_loop_budget
  prefix_fuel columnBound_mono input_columns Profile.bind Profile.weaken profile_arithmetic profile_pure
  profile_query from LinftySVP.Layered.Proofs.C5.Cost
open private matRead from LinftySVP.Layered.Proofs.C5.Slide
open private ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem short_at {x m d} (hx : Large x) (o : Oracle) (B : Mat m d) (k : ℕ)
    (h : FullColRank B) (ws : width B ≤ x) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k) :
    Profile (shortVia o B k) o k (x^(10^27)) := by
  let b := slideExponent x
  let M := x^(10^26)
  have dm : m ≤ x := by unfold width at ws; omega
  have ds : d ≤ x := by unfold width at ws; omega
  have eb : b ≤ x^16 := by unfold b slideExponent slideFuelBound; cwork_bound hx
  have widths (U : Change d) {a} (st : SlideState B U a) (ab : a ≤ b) :
      width (applyChange B U)+width (intMatrixRat U) ≤ x^128 :=
    power_raise hx (change_bound hx B h U (power_one ws) (columnBound_mono st.2 (ab.trans eb))) (by decide)
  have tpr : TourPrice B o k b M := by
    apply TourPrice.mk
    · intro U a st room p r inside pos rk side
      have wu := (Nat.le_add_left ..).trans (widths U st room)
      have mv := move_at hx o B h U st.1 dm ds (power_raise hx (power_one ws) (by decide : 1 ≤ 128))
        wu p r inside pos rk ex side
      exact Profile.weaken mv le_rfl (power_raise hx le_rfl (by decide))
    · intro U V su sv
      have u := (Nat.le_add_right ..).trans (widths U su le_rfl)
      have v := (Nat.le_add_right ..).trans (widths V sv le_rfl)
      unfold arithmeticFee M
      cwork_bound hx
  let q := prefixVolume (denominator B) B (d-k)
  let f := q.num.natAbs.size+1
  have fu : f ≤ slideFuelBound x := by
    apply (prefix_fuel B h (Nat.sub_le d k)).trans
    unfold slideFuelBound
    gcongr
  have start : SlideState B 1 (2*x) := ⟨by simp,by rw [ArithmeticProof.initial_basis]; exact input_columns B x ws⟩
  have enough : 2*x+f*((d+3)*(2*d+1)) ≤ b := by dsimp only [b,slideExponent]; gcongr
  have loop := slide_loop_budget o B h hq hk ex tpr f 1 (2*x) start enough
  let U := (slide o B k).out
  let C := applyChange B U
  let H := block C 0 k
  have su : SlideState B U b := loop.2
  have u := widths U su le_rfl
  have cw : width C ≤ x^128 := (Nat.le_add_right ..).trans u
  have uw : width (intMatrixRat U) ≤ x^128 := (Nat.le_add_left ..).trans u
  have hc : FullColRank C := fullColRank_mul_intMatrix B h U su.1
  have hp : FullColRank H := block_rank C hc 0 k (by omega)
  have hw := block_bound hx C hc cw 0 k (by omega)
  change width H ≤ _ at hw
  let z := (o H).out
  have zw := (exact_digits_at hx o H hp hw (by omega) le_rfl ex).2
  change zwidth z ≤ _ at zw
  have qp := profile_query o H (by omega) le_rfl hp (w := M)
    (by change arithmeticFee (width H+zwidth z)+1 ≤ M; unfold arithmeticFee M; cwork_bound hx)
    (power_raise hx hw (by decide))
  let firstFee := width B+q.num.natAbs.size
  let lastFee := width B+width C+width H+width (intMatrixRat U)+zwidth z
  have fuel : f ≤ x^8 := fu.trans (by unfold slideFuelBound; cwork_bound hx)
  have num : q.num.natAbs.size ≤ x^8 := (Nat.le_succ _).trans fuel
  have Q : Profile (slide o B k) o k (arithmeticFee firstFee+(f*((d+4)*M)+1)) :=
    Profile.bind (profile_arithmetic () o k firstFee) (f := fun _ => slideLoop o B k f 1) loop.1
  have tr : Profile (shortVia o B k) o k
      ((arithmeticFee firstFee+(f*((d+4)*M)+1))+(M+(arithmeticFee lastFee+0))) := by
    unfold shortVia
    simp only [matRead]
    apply Profile.bind Q
    apply Profile.bind qp
    apply Profile.bind (profile_arithmetic () o k lastFee)
    exact profile_pure _ _ _
  apply Profile.weaken tr le_rfl
  dsimp only [firstFee,lastFee,arithmeticFee,M]
  cwork_bound hx

end LinftySVP.Layered.Main.C5.WorkBits
