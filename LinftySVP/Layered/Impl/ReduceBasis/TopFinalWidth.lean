import LinftySVP.Layered.Impl.ReduceBasis.TopPublicCores

/-! The width of the final canonical basis, from the proved reduction
geometry, and the v2 row without a final-width premise. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Model C5 FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial FasterSVP.GDD26.A4Math
open Structured Kit ArrayKernel Assembly

/-- The final basis is size reduced in the input lattice with GS norms at most
`2(n+1)·λ_n`; its encoding is at most `40·(width A)^4`. -/
theorem final_width_explicit {n} (A : RationalBasis n) (h : ValidInput A) :
    C5.width (runReduction A).out ≤ 40*(C5.width A)^4 := by
  let s := size A
  have ns : n ≤ s := Encoding.basis_dim_le_size A
  have sn : 1 ≤ s := h.1.trans ns
  have ws : s ≤ C5.width A := by unfold C5.width; dsimp [s]; omega
  have w4 : C5.width A ≤ (C5.width A)^4 := by
    simpa using (Nat.pow_le_pow_right (sn.trans ws) (by decide : 1 ≤ 4))
  have spec := reductionGeometry_holds concreteImage A h
  change GeometricPreprocOk A (runReduction A).out ((Model.reductionFactor n : ℝ) * lambdaN A) at spec
  obtain ⟨same,red,gsb⟩ := spec
  let C := (runReduction A).out
  have rf : ((Model.reductionFactor n : ℕ) : ℝ) ≤ (2:ℝ)^(n+1) := by
    have : Model.reductionFactor n ≤ 2^(n+1) := by
      unfold Model.reductionFactor
      have := Nat.lt_two_pow_self (n := n)
      rw [pow_succ]; omega
    exact_mod_cast this
  have mag (r j : Fin n) : |(C r j:ℝ)| ≤ (2:ℝ)^(6*s^1) := by
    have aux : (n:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast ns.trans (Nat.lt_two_pow_self : s < 2^s).le
    calc
      _ ≤ FasterSVP.GDD26.norm (col C j) := by
        simpa only [col] using (abs_coord_le_infNorm (col C j) r).trans (infNorm_le_euclidean _)
      _ ≤ n*((Model.reductionFactor n : ℝ)*lambdaN A) :=
        sizeReduced_column_bound C red (mul_nonneg (by positivity) (lambdaN_nonneg A)) gsb j
      _ ≤ (2:ℝ)^s * (2^(n+1)*2^(3*s)) := mul_le_mul aux
          (mul_le_mul rf (lambdaN_le_two_pow_size A h.1 h.2) (lambdaN_nonneg A) (by positivity))
          (mul_nonneg (by positivity) (lambdaN_nonneg A)) (by positivity)
      _ = (2:ℝ)^(s+(n+1)+3*s) := by simp only [pow_add,mul_assoc]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by simp; omega)
  have cost := size_polynomial_of_sameLattice_entry_bound A C h.1 same 6 1 mag
  have cs : s^4 ≤ (C5.width A)^4 := Nat.pow_le_pow_left ws 4
  change (n+n+size C+1) ≤ 40*(C5.width A)^4
  change size C ≤ 29*s^4 at cost
  omega

private theorem payload_big (a : Input) : 16*(a.n+a.S+2)^4 ≤ payloadBits a := by
  have pw : (a.n+a.S+2)^4 ≤ (a.n+a.S+2)^256 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 16*(a.n+a.S+2)^4 ≤ 10^20*(a.n+a.S+2)^256 := Nat.mul_le_mul (by norm_num) pw
    _ ≤ _ := by (unfold payloadBits; exact Nat.le_add_left _ _)

/-- Any matrix within `40·(width A)^4` of a reachable input fits `stdWidth`. -/
theorem std_of_forty {a : Input} {A : RationalBasis a.n} (h : ReachableRequest a A) {X : ℕ}
    (r : X ≤ 40*(C5.width A)^4) : X ≤ stdWidth a := by
  have g := reachable_width h
  set N := a.n+a.S+2 with hN
  set P := payloadBits a with hP
  have hP16 : 16*N^4 ≤ P := payload_big a
  have N1 : 1 ≤ N := by omega
  have nN : a.n ≤ N := by omega
  have N4 : 1 ≤ N^4 := Nat.one_le_pow _ _ N1
  have P12 : 12 ≤ P := by omega
  have sq : a.n*a.n ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul nN nN
  have N2 : N ≤ N^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left N N1
  have W : C5.width A ≤ 5*N^2*P := by
    have t1 : a.n*a.n*(4*P+3) ≤ N^2*(4*P+3) := Nat.mul_le_mul_right _ sq
    have t2 : N^2*(4*P+3)+9*N^2 ≤ 5*N^2*P := by nlinarith
    omega
  have W4 : (C5.width A)^4 ≤ (5*N^2*P)^4 := Nat.pow_le_pow_left W 4
  have sqP : 256*N^8 ≤ P^2 := by
    have := Nat.mul_le_mul hP16 hP16
    calc 256*N^8 = (16*N^4)*(16*N^4) := by ring
      _ ≤ P*P := this
      _ = P^2 := by ring
  have core : 40*(5*N^2*P)^4 ≤ 100*P^6 := by
    have e1 : 40*(5*N^2*P)^4 = 25000*(N^8*P^4) := by ring
    have e2 : 100*P^6 = 100*(P^2*P^4) := by ring
    rw [e1,e2]
    have := Nat.mul_le_mul_right (P^4) sqP
    nlinarith
  have top : P^6 ≤ (a.n+a.S+P+2)^6 := Nat.pow_le_pow_left (by omega) 6
  have std : stdWidth a=100*(a.n+a.S+P+2)^6 := rfl
  rw [std]
  calc X ≤ 40*(C5.width A)^4 := r
    _ ≤ 40*(5*N^2*P)^4 := Nat.mul_le_mul_left _ W4
    _ ≤ 100*P^6 := core
    _ ≤ _ := Nat.mul_le_mul_left _ top

/-- The final canonical words fit the public operand width. -/
theorem final_words {a : Input} {w : Window} {A : RationalBasis a.n} (h : ReachableRequest a A)
    (sz : sized w a 2 (wordsB A)) :
    ∀ i, bits (SlideWire.word (reduceSuffix (rounds A a.n).out 0) i) ≤ (w.env 0).width := by
  rw [← final_out]
  apply wordBits
  intro r c
  have wd := std_of_forty h (final_width_explicit A h.1.1)
  have e := entry_bits_le_width (runReduction A).out r c
  constructor
  · apply stdBelow sz; change ((runReduction A).out r c).num.natAbs.size ≤ _; omega
  · apply stdBelow sz; change ((((runReduction A).out r c).den : ℤ)).natAbs.size ≤ _
    rw [Int.natAbs_natCast]; omega

/-- `CoresV2` without its final-width conjunct, which is now proved. -/
def CoresV2' (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n),
    (SlideTopV2.installed s).available (SlideTopV2.installed s).reduction (.reduceBasis A) w →
    sized w a 2 (wordsB A) →
    (∀ j : Fin a.n, ∃ (selTop insTop : ℕ) (fees : Fin 6 → ℕ),
      FivePieces (SlideQueryV2.code s) (MV.ChildText.short s.code) (rounds A j.val).out j
        (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) w selTop insTop fees ∧
      SuffixCore w (lifted (rounds A j.val).out j) (frameBase w a.n) (workBase (frameBase w a.n) a.n) 6 j.val
        (fees 5) ∧
      (∀ i, bits (SlideWire.word (lifted (rounds A j.val).out j) i) ≤ (w.env 0).width) ∧
      selTop ≤ w.hi ∧ insTop ≤ w.hi ∧
      roundFee (fun k => if k=5 then suffixFee a.n (fees 5) else fees k)+3 ≤ (oneRound (rounds A j.val).out j).work) ∧
    ∃ coreFee, SuffixCore w (rounds A a.n).out (frameBase w a.n) (workBase (frameBase w a.n) a.n) 40 0 coreFee ∧
      enterSteps+suffixFee a.n coreFee+2 ≤
        arithmeticFee (C5.width (rounds A a.n).out+C5.width (reduceSuffix (rounds A a.n).out 0))

theorem cores_of_cores' (s : SlideOracleV2.Interface (@exactMV)) (h : CoresV2' s) : CoresV2 s := by
  intro a w A hc sz
  obtain ⟨each,coreFee,core,last⟩ := h a w A hc sz
  exact ⟨each,coreFee,core,final_words (SlideTopV2.reachable hc) sz,last⟩

theorem concreteV2_of_cores' (s : SlideOracleV2.Interface (@exactMV)) (eqCode : s.code=exactText)
    (h : CoresV2' s) : ∃ row : SlotCert concreteImage .reduceBasis, AtSelected concreteImage .reduceBasis row :=
  concreteV2_of_cores s eqCode (cores_of_cores' s h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
