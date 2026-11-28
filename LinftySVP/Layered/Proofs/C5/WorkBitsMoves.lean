import LinftySVP.Layered.Proofs.C5.WorkBitsPrimal

namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open private ProfiledChange ProfiledChange.mk ProfiledChange.trace ProfiledChange.change ProfiledChange.basis
  LocalChange LocalChange.work LocalChange.calls LocalChange.change LocalChange.basis Profile.weaken Profile.bind profile_empty profile_query
  profile_arithmetic lll_no_calls from LinftySVP.Layered.Proofs.C5.Cost
open private rev_rank embed_unit matRead primal_unit_all dualMove_unit_all moveAt_out combine_unit
  from LinftySVP.Layered.Proofs.C5.Slide

theorem dual_at {x e m d k} (hx : Large x) (o : Oracle) (B : Mat m d) (h : FullColRank B)
    (hd : 0 < d) (dk : d ≤ k) (ex : ExactUpTo o k) (hm : m ≤ x) (dx : d ≤ x)
    (w : width B ≤ x^e) : ProfiledChange B (dualMove o B) o k (x^(10^17*(e+1))) := by
  let D := reverseDual B
  let U := (primal o D).out
  let V := returnDual U
  let C := applyChange B V
  let W := (lll C).out
  let T := combine V W
  have dw := reverse_bound hx B h w
  have p := primal_at hx o D (rev_rank B h) hd dk ex hm dx dw
  have uw := (ProfiledChange.change p)
  change width (intMatrixRat U) ≤ _ at uw
  have vu := (returnDual_spec B h U (primal_unit_all o D)).1
  have vw := return_bound hx U (primal_unit_all o D) uw
  have cw := product_width hx _ _ hm dx dx w vw
  change width C ≤ _ at cw
  have ll := lll_at hx C (fullColRank_mul_intMatrix B h V vu) cw
  have lw := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ll)
  change (lll C).work ≤ _ at lw
  have ww := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans ll)
  change width (intMatrixRat W) ≤ _ at ww
  have tw := product_width hx _ _ dx dx dx vw ww
  rw [show intMatrixRat (returnDual U)*intMatrixRat W = intMatrixRat T by simp only [T,V,combine,intMatrixRat,Matrix.map_mul]] at tw
  change width (intMatrixRat T) ≤ _ at tw
  have tidy := tidy_at hx B h T (combine_unit vu (lll_unit C)) hm dx w tw
  let f := width B+width D
  let g := width C+width (intMatrixRat U)+width (intMatrixRat V)
  have rp := profile_empty o k _ (lll_no_calls C) lw
  have tp := profile_empty o k _ (LocalChange.calls tidy) (LocalChange.work tidy)
  let M := x^(5*10^16*(e+1))
  change width D ≤ _ at dw
  change width (intMatrixRat V) ≤ _ at vw
  have f₁ : arithmeticFee f ≤ M := by dsimp only [f,arithmeticFee,M]; cwork_fixed hx
  have f₂ : arithmeticFee g ≤ M := by dsimp only [g,arithmeticFee,M]; cwork_fixed hx
  have tr : Profile (dualMove o B) o k (M+(M+(M+(M+M)))) := by
    unfold dualMove
    simp only [matRead]
    apply Profile.bind (Profile.weaken (profile_arithmetic () o k f) le_rfl f₁)
    apply Profile.bind (Profile.weaken (ProfiledChange.trace p) le_rfl (power_raise hx le_rfl (by cwork_degree)))
    apply Profile.bind (Profile.weaken (profile_arithmetic () o k g) le_rfl f₂)
    exact Profile.bind (Profile.weaken rp le_rfl (power_raise hx le_rfl (by cwork_degree)))
      (f := fun W => C5.tidy B (combine V W)) (Profile.weaken tp le_rfl (power_raise hx le_rfl (by cwork_degree)))
  have val : (dualMove o B).out = (C5.tidy B T).out := by simp only [dualMove,matRead,Bind.bind,C,T,V,U,W,D]
  refine ProfiledChange.mk (Profile.weaken tr le_rfl ?_) ?_ ?_
  · dsimp only [M]; cwork_fixed hx
  · rw [val]; exact power_raise hx (LocalChange.change tidy) (by cwork_degree)
  · rw [val]; exact power_raise hx (LocalChange.basis tidy) (by cwork_degree)

theorem move_at {x e m d k} (hx : Large x) (o : Oracle) (B : Mat m d) (h : FullColRank B)
    (U : Change d) (hu : IsUnit U.det) (hm : m ≤ x) (dx : d ≤ x)
    (bs : width B ≤ x^e) (us : width (intMatrixRat U) ≤ x^e)
    (p r : ℕ) (inside : p+r ≤ d) (pos : 0 < r) (rk : r ≤ k) (ex : ExactUpTo o k) (side : Bool) :
    Profile (moveAt o B U p r side) o k (x^(10^22*(e+1))) := by
  let C := applyChange B U
  let A := block C p r
  let call := if side then dualMove o A else primal o A
  let V := call.out
  let T := combine U (embed p V)
  have cw := product_width hx B _ hm dx dx bs us
  change width C ≤ _ at cw
  have hc := fullColRank_mul_intMatrix B h U hu
  have aw := block_bound hx C hc cw p r inside
  have ha := block_rank C hc p r inside
  have rx : r ≤ x := by omega
  have mv : ProfiledChange A call o k (x^(10^17*((14*(max e e+16)+8)+1))) := by
    cases side with
    | true => exact dual_at hx o A ha pos rk ex hm rx aw
    | false =>
      have z := primal_at hx o A ha pos rk ex hm rx aw
      exact ProfiledChange.mk (Profile.weaken (ProfiledChange.trace z) le_rfl (power_raise hx le_rfl (by cwork_degree)))
        (power_raise hx (ProfiledChange.change z) (by cwork_degree)) (power_raise hx (ProfiledChange.basis z) (by cwork_degree))
  have vu : IsUnit V.det := by cases side <;> [exact primal_unit_all o A; exact dualMove_unit_all o A]
  have em := embed_bound hx (d := d) p V dx (ProfiledChange.change mv)
  have tw := product_width hx _ _ dx dx dx us em
  rw [show intMatrixRat U*intMatrixRat (embed (d := d) p V) = intMatrixRat T by simp only [T,combine,intMatrixRat,Matrix.map_mul]] at tw
  have tidy := tidy_at hx B h T (combine_unit hu (embed_unit p inside V vu)) hm dx bs tw
  let f := width B+width C+width A+width (intMatrixRat U)
  let M := x^(5*10^21*(e+1))
  change width A ≤ _ at aw
  have fee : arithmeticFee f ≤ M := by dsimp only [f,M,arithmeticFee]; cwork_fixed hx
  have tr : Profile (moveAt o B U p r side) o k (M+(M+M)) := by
    unfold moveAt
    simp only [matRead]
    apply Profile.bind (Profile.weaken (profile_arithmetic () o k f) le_rfl fee)
    have cp : Profile call o k M := Profile.weaken (ProfiledChange.trace mv) le_rfl
      (power_raise hx le_rfl (by cwork_degree))
    have both := Profile.bind cp (f := fun V => C5.tidy B (combine U (embed p V)))
      (profile_empty o k M (LocalChange.calls tidy) (power_raise hx (LocalChange.work tidy) (by cwork_degree)))
    cases side <;> exact both
  exact Profile.weaken tr le_rfl (by dsimp only [M]; cwork_fixed hx)

end LinftySVP.Layered.Main.C5.WorkBits
