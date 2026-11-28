import LinftySVP.Layered.Proofs.GridCost
import LinftySVP.Layered.Proofs.Gamma
import LinftySVP.Layered.Proofs.C5.Words
import LinftySVP.Layered.Proofs.LeafProposalBound

/-! Count the actual leaf loop, reserved merge scans, and recursive build. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model PhaseCosts FasterSVP.GDD26 Preprocessing.ClosureB07Polynomial
open scoped Classical

namespace PhaseCosts

private theorem add_encoding_le (q r : ℚ) :
    (encRat (q+r)).length ≤ 4*((encRat q).length+(encRat r).length)+5 := by
  let b := (encRat q).length+(encRat r).length
  have hqd := Rat.den_pos q
  have hrd := Rat.den_pos r
  have hnum : (q+r).num.natAbs ≤ (q.num * (r.den : ℤ) + r.num * (q.den : ℤ)).natAbs := by
    rw [Rat.add_def', Rat.num_mkRat, ite_eq_right (Nat.ne_of_gt (Nat.mul_pos hqd hrd))]
    exact Int.natAbs_ediv_le_natAbs _ _
  have hx : (q.num.natAbs*r.den).size ≤ b := by
    have h := Preprocessing.Encoding.natSize_mul_le q.num.natAbs r.den
    simp only [b, Preprocessing.Encoding.encRat_length]
    omega
  have hy : (r.num.natAbs*q.den).size ≤ b := by
    have h := Preprocessing.Encoding.natSize_mul_le r.num.natAbs q.den
    simp only [b, Preprocessing.Encoding.encRat_length]
    omega
  have num : (q+r).num.natAbs.size ≤ b+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have h := hnum.trans (Int.natAbs_add_le _ _)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    have h₁ := Nat.size_le.mp hx
    have h₂ := Nat.size_le.mp hy
    omega
  have den : (q+r).den.size ≤ b := by
    have h := (Nat.size_le_size
      (Nat.le_of_dvd (Nat.mul_pos hqd hrd)
        ((Rat.add_den_dvd_lcm q r).trans (Nat.lcm_dvd_mul _ _)))).trans
      (Preprocessing.Encoding.natSize_mul_le q.den r.den)
    simp only [b, Preprocessing.Encoding.encRat_length]
    omega
  rw [Preprocessing.Encoding.encRat_length]
  change _ ≤ 4*b+5
  omega

private theorem div_encoding_le (u v : ℚ) :
    (encRat (u/v)).length ≤ (encRat u).length+(encRat v).length := by
  rw [div_eq_mul_inv, ← Preprocessing.encRat_inv_length v]
  exact Preprocessing.Encoding.encRat_mul_length_le _ _

private theorem nat_encoding_le (m : ℕ) : (encRat (m : ℚ)).length ≤ 2*m.size+5 := by
  simp [Preprocessing.Encoding.encRat_length]
  omega

private theorem ceil_le_num (q : ℚ) : ⌈q⌉₊ ≤ q.num.natAbs :=
  Nat.ceil_le.mpr (rat_le_num_natAbs q)

private theorem ceil_encoding_le (q : ℚ) :
    (encRat (⌈q⌉₊ : ℚ)).length ≤ 2*(encRat q).length+5 := by
  have h := (nat_encoding_le ⌈q⌉₊).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le_size (ceil_le_num q))) 5)
  rw [Preprocessing.Encoding.encRat_length q]
  omega

private theorem width_encoding (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    (encRat (rationalWidth a.n ell (treeDepth a.n))).length ≤ payloadBits a := by
  have h := rationalWidth_candidate_encoding a.B a.valid.1 ell he (treeDepth a.n) (treeDepth_eq _).le
  let B := 4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B
  change _ ≤ B at h
  have hB : B ≤ (depthSearchBound a.n+1)*B := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [B] at h hB
  unfold payloadBits meshBits
  omega

private theorem scale_encoding (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    (encRat ell).length ≤ payloadBits a := by
  have h : (encRat ell).length ≤ candidateEncodingBound a.B :=
    scaleGrid_encoding_polynomial a.B a.valid.1 ell he
  unfold payloadBits meshBits
  omega

private def radiusFactor (n : ℕ) : ℕ := 4*n^3*(2*(n+1))
private def paddedWidthEncoding (a : Input) : ℕ :=
  4*(payloadBits a+(2*radiusFactor a.n+5+payloadBits a))+5
private def proposalEncoding (a : Input) : ℕ :=
  (2*(6*hMajor a.n+2*a.n+2)+5)+(a.n*(paddedWidthEncoding a+payloadBits a)+7)
private def leafDigitBits (a : Input) : ℕ :=
  (paddedWidthEncoding a+payloadBits a+1)*a.n
private def leafCoinBits (a : Input) : ℕ := 3*proposalEncoding a+5

private theorem padded_width_poly : Poly Input.X paddedWidthEncoding := by
  let c := fun k => Poly.constant (X := Input.X) k
  have radius := ((c 4).mul (dim_poly.pow 3)).mul
    ((c 2).mul (dim_poly.add Input.positive (c 1)))
  have fmax := (((c 2).mul radius).add Input.positive (c 5)).add Input.positive payload_poly
  exact ((c 4).mul (payload_poly.add Input.positive fmax)).add Input.positive (c 5)

private theorem proposal_encoding_poly : Poly Input.X proposalEncoding := by
  let c := fun k => Poly.constant (X := Input.X) k
  have intensity := (((c 6).mul h_major_poly).add Input.positive ((c 2).mul dim_poly)).add
    Input.positive (c 2)
  have count := ((c 2).mul intensity).add Input.positive (c 5)
  have ratio := padded_width_poly.add Input.positive payload_poly
  exact count.add Input.positive ((dim_poly.mul ratio).add Input.positive (c 7))

private theorem leaf_digit_poly : Poly Input.X leafDigitBits :=
  ((padded_width_poly.add Input.positive payload_poly).add Input.positive (Poly.constant 1)).mul
    dim_poly

private theorem leaf_coin_poly : Poly Input.X leafCoinBits :=
  ((Poly.constant 3).mul proposal_encoding_poly).add Input.positive (Poly.constant 5)

private theorem padded_width_encoding (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1) :
    (encRat (rationalWidth a.n ell (treeDepth a.n)+fmax a.n ell)).length ≤ paddedWidthEncoding a := by
  have hf : fmax a.n ell = (radiusFactor a.n : ℚ)*ell := by
    rw [fmax_default]
    simp only [radiusFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have f := (Preprocessing.Encoding.encRat_mul_length_le (radiusFactor a.n : ℚ) ell).trans
    (Nat.add_le_add (encRat_nat_length_le _) (scale_encoding a ell he))
  rw [← hf] at f
  unfold paddedWidthEncoding
  exact (add_encoding_le _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add (width_encoding a ell he) f)) 5)

private theorem leaf_digit_bound (a : Input) (d : GridData a.n)
    (he : d.ell ∈ scaleGrid a.B a.valid.1) (hδ : (encRat d.delta).length ≤ payloadBits a) :
    ((2*⌈(rationalWidth a.n d.ell (treeDepth a.n)+fmax a.n d.ell)/d.delta⌉).toNat)^a.n ≤
      2^(leafDigitBits a) := by
  let q := (rationalWidth a.n d.ell (treeDepth a.n)+fmax a.n d.ell)/d.delta
  have hq : (encRat q).length ≤ paddedWidthEncoding a+payloadBits a :=
    (div_encoding_le _ _).trans (Nat.add_le_add (padded_width_encoding a d.ell he) hδ)
  have hn : q.num.natAbs ≤ 2^(paddedWidthEncoding a+payloadBits a) := by
    rw [Preprocessing.Encoding.encRat_length] at hq
    exact (Nat.size_le.mp (show q.num.natAbs.size ≤ _ by omega)).le
  have ht : (2*⌈q⌉).toNat ≤ 2*⌈q⌉₊ := by
    by_cases hc : 0 ≤ ⌈q⌉
    · rw [Int.toNat_mul (by decide) hc, Int.ceil_toNat]
      rfl
    · rw [Int.toNat_of_nonpos (by omega)]
      exact Nat.zero_le _
  change ((2*⌈q⌉).toNat)^a.n ≤ 2^((paddedWidthEncoding a+payloadBits a+1)*a.n)
  apply pow_le_two_pow_mul _ a.n
  rw [pow_succ, Nat.mul_comm _ 2]
  exact ht.trans (Nat.mul_le_mul_left 2 ((ceil_le_num q).trans hn))

private theorem leaf_coin_bound (a : Input) (d : GridData a.n)
    (he : d.ell ∈ scaleGrid a.B a.valid.1) :
    (proposals d / (⌈proposals d⌉₊ : ℚ)).den ≤ 2^(leafCoinBits a) := by
  have hN : (N a.n).size ≤ 6*hMajor a.n+2*a.n+2 := by
    have hb := Implementation.ClosureThreshold.N_bits a.n
    change (N a.n).size ≤ _ at hb
    have hh : h a.n ≤ hMajor a.n := h_polynomial a.n
    omega
  let R := rationalWidth a.n d.ell (treeDepth a.n)
  let p := (R+fmax a.n d.ell)/R
  have hp : (encRat p).length ≤ paddedWidthEncoding a+payloadBits a :=
    (div_encoding_le _ _).trans
      (Nat.add_le_add (padded_width_encoding a d.ell he) (width_encoding a d.ell he))
  have hprops : (encRat (proposals d)).length ≤ proposalEncoding a :=
    (Preprocessing.Encoding.encRat_mul_length_le (N a.n : ℚ) (p^a.n)).trans
      (Nat.add_le_add ((nat_encoding_le _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hN) 5))
        ((encRat_pow_length_le p a.n).trans (Nat.add_le_add_right (Nat.mul_le_mul_left a.n hp) 7)))
  apply den_le_of_encoding
  have h := (div_encoding_le (proposals d) (⌈proposals d⌉₊ : ℚ)).trans
    (Nat.add_le_add hprops (ceil_encoding_le (proposals d)))
  unfold leafCoinBits
  omega

private def leafStepBound (a : Input) : ℕ :=
  drawCost (attempts a.n a.S) (leafDigitBits a) +
    (overhead a.n a.S + ((drawCost (attempts a.n a.S) (leafCoinBits a)+2)+overhead a.n a.S))

private theorem leaf_step_poly : Poly Input.X leafStepBound := by
  have coin := (draw_poly leaf_coin_poly).add Input.positive (Poly.constant 2)
  exact (draw_poly leaf_digit_poly).add Input.positive
    (fee_poly.add Input.positive (coin.add Input.positive fee_poly))

private theorem leaf_step_ops (a : Input) (d : GridData a.n) (c : Vec a.n) (xs : List (Vec a.n))
    (he : d.ell ∈ scaleGrid a.B a.valid.1) (hδ : (encRat d.delta).length ≤ payloadBits a) :
    (leafStep a.S d c xs).OpsLe (leafStepBound a) := by
  unfold leafStep leafStepBound
  apply andThen_ops (uniform_ops (leaf_digit_bound a d he hδ))
  intro x _
  apply Comp.opsLe_pay
  split
  · exact andThen_ops (bernoulli_ops (leaf_coin_bound a d he)) (fun _ _ => costed_ops _ _)
  · exact ops_mono (pure_ops _) (Nat.zero_le _)

private def leafBound (a : Input) := 3+3*N a.n*leafStepBound a

private theorem leaf_bound_exp : Exp Input.n Input.X leafBound := by
  have hN : Exp Input.n Input.X (fun a => N a.n) :=
    list_cap_exp.mono fun a => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  exact (Exp.ofPoly (Poly.constant 3)).add Input.positive
    ((hN.mulPoly (Poly.constant 3)).mono (fun a => (Nat.mul_comm 3 (N a.n)).le)
      |>.mulPoly leaf_step_poly)

private theorem leaf_ops (a : Input) (d : GridData a.n) (c : Vec a.n)
    (he : d.ell ∈ scaleGrid a.B a.valid.1) (hδ : (encRat d.delta).length ≤ payloadBits a) :
    (leaf a.S d c).OpsLe (leafBound a) := by
  let step (_ : ℕ) (acc : Comp (Answer (List (Vec a.n)))) := andThen acc (leafStep a.S d c)
  have iter (k : ℕ) :
      (Nat.rec (motive := fun _ => Comp (Answer (List (Vec a.n)))) (costed 3 (.ok [])) step k).OpsLe
        (3+k*leafStepBound a) := by
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact costed_ops 3 (Except.ok [] : Answer (List (Vec a.n)))
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact andThen_ops ih (fun xs _ => leaf_step_ops a d c xs he hδ)
  have hcount := LeafProposalBound.proposals_le d a.valid.1 (scaleGrid_positive a.B a.valid.1 a.valid.2 he)
  exact map_ops _ (ops_mono (iter _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) 3))

private def mergeCoinBits (a : Input) := 3*hMajor a.n+7*a.n

private theorem merge_coin_poly : Poly Input.X mergeCoinBits :=
  ((Poly.constant 3).mul h_major_poly).add Input.positive ((Poly.constant 7).mul dim_poly)

private theorem merge_coin_bound (a : Input) : (q a.n).den ≤ 2^(mergeCoinBits a) := by
  have h : (q a.n).den ∣ 19^a.n*N a.n := by
    rw [q_integer_representation, div_eq_mul_inv]
    simpa only [Rat.den_natCast, Rat.inv_natCast_den_of_pos (q_denominator_pos a.n), Nat.one_mul]
      using Rat.mul_den_dvd ((40^a.n : ℕ) : ℚ) (((19^a.n*N a.n : ℕ) : ℚ)⁻¹)
  apply (Nat.le_of_dvd (q_denominator_pos a.n) h).trans
  apply (q_denominator_bound a.n).trans
  apply Nat.pow_le_pow_right (by decide)
  have hh : Algorithm.h a.n ≤ hMajor a.n := h_polynomial a.n
  unfold mergeCoinBits
  omega

private theorem scan_ops {n fee cap U : ℕ} {draw : Comp (Answer Bool)}
    (hfee : 0 < fee) (hd : draw.OpsLe U) (R r : ℚ) (ps : List (Vec n × Vec n))
    (left : ℕ) (xs : List (Vec n)) :
    (mergeScanWith fee cap draw R r ps left xs).OpsLe ((left+1)*(fee+U+3)) := by
  let F := fee+U+3
  have bound (l : ℕ) : F ≤ (l+1)*F := Nat.le_mul_of_pos_left _ (by omega)
  induction ps generalizing left xs with
  | nil => exact ops_mono (costed_ops 3 _) ((show 3 ≤ F by dsimp [F]; omega).trans (bound left))
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [mergeScanWith, guardWork_def]
    by_cases h : fee ≤ left
    · rw [ite_eq_left h]
      simp only
      have rest : ∀ ys, (mergeScanWith fee cap draw R r ps (left-fee) ys).OpsLe (left*F) :=
        fun ys => ops_mono (ih _ _) (Nat.mul_le_mul_right F (by omega))
      have step : (if eligible R r x y then
          andThen draw (fun keep => match (if keep then appendBelow cap xs (x-y) else .ok xs) with
            | .error e => Comp.pure (.error e)
            | .ok ys => mergeScanWith fee cap draw R r ps (left-fee) ys)
          else mergeScanWith fee cap draw R r ps (left-fee) xs).OpsLe (U+left*F) := by
        split
        · apply andThen_ops hd
          intro keep _
          split
          · exact ops_mono (pure_ops _) (Nat.zero_le _)
          · exact rest _
        · exact ops_mono (rest xs) (Nat.le_add_left ..)
      apply ops_mono (Comp.opsLe_pay _ step)
      change _ ≤ (left+1)*F
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [F] at *
      omega
    · rw [ite_eq_right h]
      exact ops_mono (costed_ops _ _) ((show fee+3 ≤ F by dsimp [F]; omega).trans (bound left))

private def mergeBound (a : Input) :=
  let w := Wcap a.n a.S
  let f := overhead a.n a.S
  w+(w+1)*(f+(drawCost (attempts a.n a.S) (mergeCoinBits a)+2)+3)

private theorem merge_bound_exp : Exp Input.n Input.X mergeBound := by
  have coin := (draw_poly merge_coin_poly).add Input.positive (Poly.constant 2)
  have each := (fee_poly.add Input.positive coin).add Input.positive (Poly.constant 3)
  exact work_cap_exp.add Input.positive
    ((work_cap_exp.add Input.positive (Exp.ofPoly (Poly.constant 1))).mulPoly each)

private theorem merge_ops (a : Input) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n)) :
    (merge a.S d j xs ys).OpsLe (mergeBound a) := by
  let W := Wcap a.n a.S
  let F := overhead a.n a.S
  let C := drawCost (attempts a.n a.S) (mergeCoinBits a)+2
  let setup := (3^a.n+xs.length+ys.length+1)*F
  have hf : 0 < F := Implementation.ClosureThreshold.price_pos a.n a.S
  unfold merge reserved
  change (match guardWork W setup with
    | .error e => costed 3 (Except.error e : Answer (List (Vec a.n)))
    | .ok left => Comp.pay setup (mergeScan a.S _ _ _ left [])).OpsLe (W+(W+1)*(F+C+3))
  rw [guardWork_def]
  by_cases h : setup ≤ W
  · rw [ite_eq_left h]
    have hc : (bernoulli (q a.n) (attempts a.n a.S)).OpsLe C := bernoulli_ops (merge_coin_bound a)
    have scan := scan_ops (n := a.n) (cap := Lcap a.n) hf hc
    apply ops_mono (Comp.opsLe_pay setup (scan _ _ _ (W-setup) []))
    exact Nat.add_le_add h (Nat.mul_le_mul_right _ (by omega))
  · rw [ite_eq_right h]
    have hb : F+C+3 ≤ (W+1)*(F+C+3) := Nat.le_mul_of_pos_left _ (by omega)
    exact ops_mono (costed_ops 3 _) (by omega)

private theorem glue_exp : Exp Input.n Input.X (fun a => packetGlue a.n a.S) := by
  have h := ((Poly.constant 4).mul dim_poly).add Input.positive (Poly.constant 16)
  exact (Exp.ofPoly fee_poly).add Input.positive
    ((list_cap_exp.mulPoly h).mono (fun a => (Nat.mul_comm _ _).le) |>.mulPoly fee_poly)

private def shiftBound (a : Input) :=
  drawCost (attempts a.n a.S) (shiftBits a)+overhead a.n a.S

private def nodeBound (a : Input) :=
  packetGlue a.n a.S+shiftBound a+mergeBound a+leafBound a

private theorem node_bound_exp : Exp Input.n Input.X nodeBound := by
  have sh : Poly Input.X shiftBound := (draw_poly shift_bits_poly).add Input.positive fee_poly
  exact (((glue_exp.add Input.positive (Exp.ofPoly sh)).add Input.positive merge_bound_exp).add
    Input.positive leaf_bound_exp)

private theorem build_ops (a : Input) (d : GridData a.n)
    (he : d.ell ∈ scaleGrid a.B a.valid.1) (hδ : (encRat d.delta).length ≤ payloadBits a)
    (hw : WordBound a (gammaWords d.gamma)) (k : ℕ) (c : Vec a.n) :
    (build a.S d k c).OpsLe ((2^(k+1)-1)*nodeBound a) := by
  induction k generalizing c with
  | zero =>
    rw [build]
    exact ops_mono (Comp.opsLe_pay _ (leaf_ops a d c he hδ)) (by
      simp only [Nat.zero_add, pow_one, show 2-1 = 1 by decide, Nat.one_mul, nodeBound]
      omega)
  | succ k ih =>
    rw [build]
    let K := (2^(k+1)-1)*nodeBound a
    have h := Comp.opsLe_pay (packetGlue a.n a.S)
      (andThen_ops (shift_ops a d hw hδ) (fun offset _ =>
        andThen_ops (ih offset) (fun xs _ =>
          andThen_ops (ih (reduceCoset d.gamma.basis (offset-c))) (fun ys _ =>
            merge_ops a d (treeDepth a.n-(k+1)) xs ys))))
    have hn : 2^(k+1+1)-1 = 1+2*(2^(k+1)-1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos (k+1)
      omega
    apply ops_mono h
    change packetGlue a.n a.S+(shiftBound a+(K+(K+mergeBound a))) ≤
      (2^(k+1+1)-1)*nodeBound a
    rw [hn, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    unfold nodeBound at *
    change _ ≤ _ + 2*K
    omega

private theorem nodes_poly : Poly Input.X (fun a => 2^(treeDepth a.n+1)) := by
  have h := ((Poly.constant (2*32^14)).mul
    ((dim_poly.add Input.positive (Poly.constant 1)).pow 84))
  apply h.mono
  intro a
  rw [pow_succ, treeDepth_eq, computedDepth_eq_depth, Nat.mul_comm (2^depth a.n) 2, Nat.mul_assoc]
  apply Nat.mul_le_mul_left 2
  exact_mod_cast two_pow_depth_le a.n

end PhaseCosts

theorem treeCost_holds : ForReductions fun r => NodeWordsBound r → ListWordsBound r → PhaseCost r .tree := by
  intro r spec _ _
  have widths := C5.reducedWordsBound_holds gammaWordsBound_holds r spec
  obtain ⟨C,k,h⟩ := node_bound_exp.mulPoly nodes_poly
  refine ⟨C,k,?_⟩
  intro a ell he job kind reached
  cases job <;> try cases kind
  rename_i d z
  obtain ⟨g,hg,hroot⟩ : RootAt r a ell d z := reached
  have hd := (root_return hroot).1
  subst d
  let d : GridData a.n := ⟨g,ell,mesh a.B g.p ell⟩
  have hw : WordBound a (gammaWords d.gamma) := widths a ell he g hg
  have env : (2^(treeDepth a.n+1)-1)*nodeBound a ≤ exponentialPolyBound C k a.n a.S := by
    calc
      _ ≤ 2^(treeDepth a.n+1)*nodeBound a := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = nodeBound a*2^(treeDepth a.n+1) := Nat.mul_comm _ _
      _ ≤ _ := h a
  change (build a.S d (treeDepth a.n) z).OpsLe _
  exact ops_mono (build_ops a d he (reduced_mesh_encoding he hg) hw (treeDepth a.n) z) env

end LinftySVP.Layered.Main
