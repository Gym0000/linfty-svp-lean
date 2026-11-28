import LinftySVP.Layered.Impl.Prime.Kernel
import LinftySVP.Layered.Impl.Prime.Sampler

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model

private theorem clog_succ_size (v : ℕ) : Nat.clog 2 (v+1) = v.size := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_size_self v)
  · exact Nat.size_le.mpr ((Nat.lt_succ_self v).trans_le (Nat.le_pow_clog (by decide) (v+1)))

/-- Covers every proposed candidate, including rejected composites. -/
theorem candidate_width (a : Input) {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1) {p : ℕ}
    (bound : p ≤ 2*primeSearchLower a.B ell) : p.size ≤ primeBits a := by
  rw [← clog_succ_size]
  apply (primeCandidate_bit_bound a.B ell p bound).trans
  have h := primeTarget_candidate_encoding a.B a.valid.1 ell he
  unfold primeBits hMajor
  omega

private theorem width_room (a : Input) : 2*payloadBits a+24 ≤ stdWidth a := by
  let v := a.n+a.S+payloadBits a+2
  have := Nat.le_self_pow (by decide : 6 ≠ 0) v
  change _ ≤ 100*v^6
  omega

theorem candidate_space (a : Input) (w : Window) {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload)
    {p : ℕ} (large : 1 < p) (bound : p ≤ 2*primeSearchLower a.B ell) : ResidueSpace w p := by
  have width := fit.2
  have room := fit.1
  have hi := w.above
  have cap := candidate_width a he bound
  have pay : primeBits a ≤ payloadBits a := by unfold payloadBits; omega
  have ww := width_room a
  refine ⟨by change 256 < _; omega,large,?_⟩
  have mul := Implementation.addressBits_mul_le p p
  change (p*p).size ≤ p.size+p.size at mul
  change (p*p).size ≤ w.width+addressBits (max w.hi 0)+2
  omega

theorem strongSteps_le (p : ℕ) (large : 1 < p) : strongSteps p ≤ 30*p.size+20 := by
  have power := Nat.lt_size.mpr (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p-1) 2))
  have size := Nat.size_le_size (Nat.sub_le p 1)
  have odd := Nat.size_le_size (Nat.div_le_self (p-1) (2^((p-1).factorization 2)))
  unfold strongSteps
  rw [splitTwos_spec (by omega)]
  dsimp only
  omega

/-- The embedded draw uses width computed from its real four-cell port and
retry cap. Both sampling sites satisfy its framed contract in a sized C3 window. -/
theorem draw_width (a : Input) (w : Window) {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload)
    {m : ℕ} (hm : 0 < m) (bound : m ≤ 2*primeSearchLower a.B ell) (old : ℤ) :
    (Draw.params m (attempts a.n a.S) hm old).W ≤ (w.env 0).width := by
  let B := payloadBits a+9
  let r := attempts a.n a.S
  let k := Nat.clog 2 m
  have size := candidate_width a he bound
  have pay : primeBits a ≤ payloadBits a := by unfold payloadBits; omega
  have ms : m < 2^B := Nat.size_le.mp (by dsimp [B]; omega)
  have ks : k ≤ B := Nat.clog_le_of_le_pow ms.le
  have pow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ks
  have bs := (Nat.lt_two_pow_self (n := B))
  have rs : r ≤ payloadBits a := by
    apply (Implementation.ClosureThreshold.attempts_value a.n a.S).trans
    unfold payloadBits bootstrapBits; omega
  have minPow : 2^9 ≤ 2^B := Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)
  have capped : 257+m+r+k+4*2^k+8 < 2^(B+4) := by
    rw [pow_add]; norm_num1 at minPow ⊢; dsimp [B] at bs ks ⊢; dsimp [B] at ms pow minPow; omega
  have width := fit.2
  change (257+m+r+k+4*2^k+8).size ≤ w.width+addressBits (max w.hi 0)+2
  have upper := Nat.size_le.mpr capped
  have std := width_room a
  dsimp [B] at upper; omega

end LinftySVP.Layered.Main.Impl.Prime
