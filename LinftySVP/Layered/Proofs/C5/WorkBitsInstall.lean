import LinftySVP.Layered.Proofs.C5.WorkBitsPrimitives

/-! Straight-line charges on the installed matrices. Products and embeddings
use the fixed ambient dimensions even when an intermediate width is larger. -/
namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open private PrimitivePrice PrimitivePrice.lll LocalChange LocalChange.mk LocalChange.calls LocalChange.work LocalChange.change LocalChange.basis lll_no_calls tidy_from_gs input_columns gs_le_column
  ColumnBound columnBound_mono shortest_digits approx_digits
  from LinftySVP.Layered.Proofs.C5.Cost
open private install_out completion_unit_all combine_unit embed_unit matRead from LinftySVP.Layered.Proofs.C5.Slide

theorem primitive_at {x} (hx : Large x) (k : ℕ) :
    PrimitivePrice (x^(k+1)) (x^((k+1)*256)) := by
  rw [pow_mul]
  exact primitive (hx.pow (by omega))

theorem lll_at {x k m d} (hx : Large x) (B : Mat m d) (h : FullColRank B) (w : width B ≤ x^k) :
    (lll B).work + width (intMatrixRat (lll B).out) + width (applyChange B (lll B).out)
      ≤ x^((k+1)*256) := PrimitivePrice.lll (primitive_at hx k) B (power_raise hx w (by omega)) h

theorem exact_digits_at {x k m d l} (hx : Large x) (o : Oracle) (B : Mat m d) (h : FullColRank B)
    (w : width B ≤ x^k) (hd : 0 < d) (dl : d ≤ l) (ex : ExactUpTo o l) :
    (o B).out ≠ 0 ∧ zwidth (o B).out ≤ x^((k+1)*256) :=
  shortest_digits (primitive_at hx k) o l B hd dl h ex (power_raise hx w (by omega))

theorem approx_digits_at {x k m d} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (w : width B ≤ x^k) (hd : 0 < d) (z : Coeff d)
    (mag : FasterSVP.GDD26.norm (position B z) ≤ 32*((d:ℝ)+1)^3*lambda1 B) :
    zwidth z ≤ x^((k+1)*256) :=
  approx_digits B hd h (primitive_at hx k) (power_raise hx w (by omega)) z mag

theorem tidy_at {x i j m d} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (U : Change d) (hu : IsUnit U.det) (hm : m ≤ x) (hd : d ≤ x)
    (bs : width B ≤ x^i) (us : width (intMatrixRat U) ≤ x^j) :
    LocalChange B (tidy B U) (x^(1000*(i+1)+16*j+2000)) := by
  let Y := applyChange B U
  let V := (tidy B U).out
  have yw : width Y ≤ x^(max i j+16) := product_width hx _ _ hm hd hd bs us
  have yr : FullColRank Y := fullColRank_mul_intMatrix B h U hu
  have mag := tidy_from_gs B U (2*width Y) (fun a =>
    (gs_le_column Y yr a).trans (input_columns Y _ le_rfl a))
  have limit : 2*width Y+d+1 ≤ x^(max i j+24) := by cwork_bound hx
  have out := change_bound hx B h V bs (columnBound_mono mag limit)
  have vw : width (intMatrixRat V) ≤ x^(20*(i+1)+(max i j+24)+64) := (Nat.le_add_left ..).trans out
  have bv : width (applyChange B V) ≤ x^(20*(i+1)+(max i j+24)+64) := (Nat.le_add_right ..).trans out
  refine LocalChange.mk rfl ?_ (power_raise hx vw (by omega)) (power_raise hx bv (by omega))
  have cost : (tidy B U).work = arithmeticFee (width B+width Y+width (intMatrixRat U)+width (intMatrixRat V)) := by
    simp only [Y,V,tidy,matRead,arithmetic,Run.work,List.map_nil,List.sum_nil,Nat.add_zero]
  rw [cost]
  unfold arithmeticFee
  cwork_bound hx

theorem install_at {x k m d} (hx : Large x) (B : Mat m d) (h : FullColRank B)
    (z : Coeff d) (nz : z ≠ 0) (pos : 0 < d) (hm : m ≤ x) (hd : d ≤ x)
    (bs : width B ≤ x^k) (zs : zwidth z ≤ x^k) :
    LocalChange B (install B z) (x^(10000000*(k+1))) := by
  let U := completion z
  let A := applyChange B U
  let T := block A 1 (d-1)
  let W := (lll T).out
  let V := combine U (embed 1 W)
  have us : width (intMatrixRat U) ≤ x^(4*k+12) :=
    (completion_bits_explicit z nz).trans (by cwork_bound hx)
  have aw : width A ≤ x^(4*k+30) :=
    power_raise hx (product_width hx _ _ hm hd hd bs us) (by omega)
  have ua := completion_unit_all z
  have ha := fullColRank_mul_intMatrix B h U ua
  have ht := block_rank A ha 1 (d-1) (by omega)
  have tw := block_bound hx A ha aw 1 (d-1) (by omega)
  let l := (14*(4*k+30)+8+1)*256
  have ll := lll_at hx T ht tw
  have lw : (lll T).work ≤ x^l := by dsimp [l]; omega
  have ww : width (intMatrixRat W) ≤ x^l := by dsimp [l,W]; omega
  have em := embed_bound hx (d := d) 1 W hd ww
  have vw : width (intMatrixRat V) ≤ x^(max (4*k+12) (l+16)+16) := by
    simpa only [V,combine,intMatrixRat,Matrix.map_mul] using product_width hx _ _ hd hd hd us em
  have uv : IsUnit V.det := combine_unit ua (embed_unit 1 (by omega) _ (lll_unit T))
  have tidy := tidy_at hx B h V uv hm hd bs vw
  have tc := LocalChange.calls tidy
  have cw := LocalChange.work tidy
  have oc := LocalChange.change tidy
  have ob := LocalChange.basis tidy
  have data : (install B z).out = (C5.tidy B V).out := install_out B z
  have calls : (install B z).calls = (lll T).calls ++ (C5.tidy B V).calls := by
    simp only [install,matRead,Bind.bind,arithmetic,List.nil_append,V,T,A,U,W]
  have cost : (install B z).work =
      arithmeticFee (width B+zwidth z+width A+width T+width (intMatrixRat U))+
      (lll T).work+(C5.tidy B V).work := by
    simp only [install,matRead,Bind.bind,arithmetic,Run.work,List.nil_append,List.map_append,List.sum_append,V,T,A,U,W]
    omega
  refine LocalChange.mk (by rw [calls,lll_no_calls,tc]; rfl) ?_ ?_ ?_
  · rw [cost]
    change width T ≤ _ at tw
    unfold arithmeticFee
    dsimp only [l] at lw
    cwork_bound hx
  · rw [data]
    apply power_raise hx oc
    dsimp [l]; omega
  · rw [data]
    apply power_raise hx ob
    dsimp [l]; omega

end LinftySVP.Layered.Main.C5.WorkBits
