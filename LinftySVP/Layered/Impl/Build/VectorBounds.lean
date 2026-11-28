import LinftySVP.Layered.Impl.Build.ClearSystem
import LinftySVP.Layered.Impl.Grid.Sharp

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Candidate
open scoped Matrix BigOperators
open private Candidate.IntegerPreimage.adjWidth Candidate.IntegerPreimage.times_power
  Candidate.IntegerPreimage.gram Candidate.IntegerPreimage.scaled_magnitude Candidate.IntegerPreimage.multiply_magnitude
  Candidate.IntegerPreimage.matrix_vec_magnitude Candidate.IntegerPreimage.numerator Candidate.IntegerPreimage.scaleFactor
  Candidate.IntegerPreimage.solveFee Candidate.IntegerPreimage.buildFee Candidate.IntegerPreimage.adjustFee
  from LinftySVP.Layered.Impl.Candidate

def budget (n T : ℕ) := 18+(7*(n*n+2*n)+15)+1+(12*(n*n)+6)+4+(19*n+3)+charge n+2+(15*n+3)+4+
  (n*(rowCount n (outBound n T)+3)+3)

private theorem count_small (n T : ℕ) : budget n T ≤ 10000*(n+2)^6*(T+1) := by
  have trunc := Nat.mul_le_mul_right (Candidate.IntegerPreimage.adjustFee n+3) (Nat.sub_le n 1)
  simp only [budget,rowCount,outBound,intBits,denBits,Nat.size_pow,charge,Candidate.IntegerPreimage.solveFee,
    Candidate.IntegerPreimage.buildFee,Candidate.IntegerPreimage.adjustFee] at *
  ring_nf at trunc ⊢; omega

private theorem regroup (a b c d e : ℕ) : a*b*(c*d)*e = (a*c*e)*(b*d) := by ac_rfl

private theorem charged_major (X : ℕ) (pos : 1 ≤ X) : 10000*X^6*((10^30+1)*X^94)*64 ≤ 10^60*X^128 := by
  have eqn := regroup 10000 (X^6) (10^30+1) (X^94) 64
  have power : X^6*X^94 = X^(6+94) := (pow_add X 6 94).symm
  exact eqn.le.trans ((Nat.mul_le_mul_left _ power.le).trans
    (Nat.mul_le_mul (by decide : 10000*(10^30+1)*64 ≤ 10^60) (Nat.pow_le_pow_right pos (by decide : 6+94 ≤ 128))))

theorem paid (x : Ctx) : budget x.a.n (Grid.Sharp.width x.a) ≤ 2*unit x := by
  let n := x.a.n
  let X := x.a.X
  let T := Grid.Sharp.width x.a
  have aux := count_small n T
  have nX : n+2 ≤ X := by have := Grid.Initial.size_pos x.a; dsimp [n,X,Input.X]; omega
  have one : 1 ≤ X^94 := Nat.one_le_pow _ _ x.a.positive
  have base : T+1 ≤ (10^30+1)*X^94 := by change 10^30*X^94+1 ≤ _; rw [Nat.add_mul]; omega
  have prod := Nat.mul_le_mul (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left nX 6)) base
  have lim : 10000*X^6*((10^30+1)*X^94) ≤ unit x := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    change 10000*X^6*((10^30+1)*X^94)*64 ≤ 10^60*X^128
    exact charged_major X x.a.positive
  exact (aux.trans (prod.trans lim)).trans (by omega)

theorem physical_width (x : Ctx) {T : ℕ} (small : T ≤ payloadBits x.a) :
    Grid.Bounds.budget x.a.n T ≤ (x.w.env 0).width := by
  have bound := Grid.Bounds.budget_fits x.a
  have le := Nat.mul_le_mul_left (100*(x.a.n+2)^8) (Nat.add_le_add_right small 1)
  have grow := Nat.pow_le_pow_right (show 0 < x.a.n+x.a.S+payloadBits x.a+2 by omega) (show 2 ≤ 6 by decide)
  have fit := x.fits.2
  change stdWidth x.a ≤ x.w.width at fit
  unfold Grid.Bounds.budget at bound ⊢
  unfold stdWidth at fit
  change _ ≤ x.w.width+addressBits (max x.w.hi 0)+2; omega

theorem arithmetic_room (n T : ℕ) :
    max T (denBits n T)+1 ≤ Grid.Bounds.budget n T ∧ T+denBits n T+3 ≤ Grid.Bounds.budget n T ∧
    width n (intBits n T) ≤ Grid.Bounds.budget n T ∧ (outBound n T).size ≤ Grid.Bounds.budget n T := by
  simp only [Grid.Bounds.budget,denBits,intBits,width,Candidate.IntegerPreimage.adjWidth,outBound,Nat.size_pow,
    Nat.max_def]
  constructor <;> repeat' apply And.intro
  all_goals try split_ifs
  all_goals ring_nf <;> omega

theorem pair_bound {q : ℚ} {D T E : ℕ} {w : Window} (sp : smallPair q T) (dw : D ≤ 2^E)
    (room : T+E+3 ≤ (w.env 0).width) : PairBound w D q := by
  have bitNat {n e : ℕ} (h : n ≤ 2^e) : n.size ≤ e+1 := (Nat.size_le_size h).trans_eq Nat.size_pow
  have dd : bits (q.den:ℤ) ≤ T+1 := bitNat sp.2
  have nn : bits q.num ≤ T+1 := bitNat sp.1
  have quo : bits ((D:ℤ)/q.den) ≤ E+1 := by
    rw [← Int.natCast_ediv]; exact bitNat ((Nat.div_le_self ..).trans dw)
  exact ⟨nn.trans (by omega),dd.trans (by omega),quo.trans (by omega),(Random.bits_mul_le ..).trans (by omega)⟩

theorem sign_room {w : Window} {n F} (hn : 0 < n) (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ)
    (m : ∀ i j, (C i j).natAbs ≤ 2^F) (r : ∀ i, (y i).natAbs ≤ 2^F) (fit : width n F ≤ (w.env 0).width) :
    ∀ i, bits (numerators C y i)+bits (denominator C hn) ≤ (w.env 0).width := by
  let G := 2*F+n
  let U := (n+2)*Candidate.IntegerPreimage.adjWidth G n
  let A := Candidate.IntegerPreimage.gram C
  have am : ∀ i j, (A i j).natAbs ≤ 2^G := by
    dsimp only [G]; rw [two_mul]
    exact Candidate.IntegerPreimage.multiply_magnitude (L := Cᵀ) (R := C) (fun i j => m j i) m
  have yr : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G := by
    dsimp only [G]; rw [two_mul]
    exact Candidate.IntegerPreimage.matrix_vec_magnitude (M := Cᵀ) (fun i j => m j i) r
  have adj := Candidate.IntegerPreimage.scaled_magnitude A am (n-1) (Nat.sub_le n 1)
  have lim : (n-1)*Candidate.IntegerPreimage.adjWidth G n+G+n ≤ U := by
    have wA : G+n ≤ Candidate.IntegerPreimage.adjWidth G n := by unfold Candidate.IntegerPreimage.adjWidth; omega
    have le := Nat.mul_le_mul_right (Candidate.IntegerPreimage.adjWidth G n) (Nat.sub_le n 1)
    dsimp only [U]; rw [Nat.add_mul]; omega
  have factor := Candidate.IntegerPreimage.multiply_magnitude am adj ⟨0,hn⟩ ⟨0,hn⟩
  have scalar : bits (denominator C hn) ≤ U+1 := by
    apply (Nat.size_le_size (factor.trans (Nat.pow_le_pow_right (by decide) (by omega : G+(n-1)*Candidate.IntegerPreimage.adjWidth G n+n ≤ U)))).trans_eq Nat.size_pow
  intro i
  have num := Candidate.IntegerPreimage.matrix_vec_magnitude adj yr i
  have hnum : bits (numerators C y i) ≤ U+1 :=
    (Nat.size_le_size (num.trans (Nat.pow_le_pow_right (by decide) lim))).trans_eq Nat.size_pow
  change 2*U+n+1 ≤ _ at fit; omega

theorem rows_bound {n F : ℕ} {w : Window} (C : Matrix (Fin n) (Fin n) ℤ) (y b : Fin n → ℤ)
    (m : ∀ i j, (C i j).natAbs ≤ 2^F) (r : ∀ i, (y i).natAbs ≤ 2^F)
    (mask : ∀ j, b j = 0 ∨ b j = 1) (fit : F+n+2 ≤ (w.env 0).width) :
    RowBounds w C y b (2^(F+n+1)) := by
  have word {z : ℤ} (h : z.natAbs ≤ 2^F) : bits z ≤ (w.env 0).width :=
    (Nat.size_le_size h).trans (Nat.size_pow.le.trans (by omega))
  have term (i j) : (C i j*b j).natAbs ≤ 2^F := by rcases mask j with h|h <;> simp [h,m i j]
  have acc (i : Fin n) (j : ℕ) : (partialSum (y i) (C i) b j).natAbs ≤ 2^(F+n+1) := by
    let terms := List.ofFn (fun t => C i t*b t)
    have size := sum_abs_le (terms.take j) (2^F) (by
      intro z hz
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hz : z ∈ terms)
      exact term i t)
    have len : (terms.take j).length ≤ n := by simp [terms]
    have big := Nat.mul_le_mul_right (2^F) len
    have mag := (Int.natAbs_add_le (y i) (terms.take j).sum).trans (Nat.add_le_add (r i) (size.trans big))
    exact mag.trans ((Candidate.IntegerPreimage.times_power (n+1) F) |> fun h => by
      rw [Nat.add_mul,Nat.one_mul] at h; simpa only [Nat.add_assoc,Nat.add_comm (2^F)] using h)
  refine ⟨fun i j => word (m i j),fun i => word (r i),fun j => ?_,fun i j => word (term i j),
    fun i j _ => (Nat.size_le_size (acc i j)).trans (Nat.size_pow.le.trans (by omega)),?_⟩
  · rcases mask j with h|h <;> rw [h]; exacts [Nat.zero_le _,by change 1 ≤ _; omega]
  · intro i
    have h := acc i n
    rw [partial_full] at h
    exact h

end LinftySVP.Layered.Main.Impl.Build.RightCore
