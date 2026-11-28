import LinftySVP.Layered.Impl.Prime.Test

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit Pilot

structure SearchLimits (w : Window) (n S Y R T : ℕ) where
  lower : 2 ≤ Y
  bankRoom : 257 ≤ w.hi
  bits : ℕ
  size : ∀ p ≤ 2*Y, p.size ≤ bits
  word : ∀ p ≤ 2*Y, Algorithm.bits (p : ℤ) ≤ (w.env 0).width
  residue : ∀ p, 1 < p → p ≤ 2*Y → ResidueSpace w p
  draw : ∀ m (hm : 0 < m), m ≤ 2*Y → (Draw.params m (attempts n S) hm 0).W ≤ (w.env 0).width
  rounds : Algorithm.bits (R : ℤ) ≤ (w.env 0).width
  trials : Algorithm.bits (T : ℤ) ≤ (w.env 0).width

namespace SearchLimits

def sampleMax (b r : ℕ) := (11+5*b)+(29*r*(b+1)+18)
def testMax (b r R : ℕ) := 10+R*(1+(sampleMax b r+(30*b+20+8))+3)+3
def trialMax (b r R : ℕ) := 2+(sampleMax b r+(1+(2+(testMax b r R+5)))+7)

theorem sample_le {p b r : ℕ} (h : p.size ≤ b) : sampleBound p r ≤ sampleMax b r := by
  have k : Nat.clog 2 p ≤ b := Nat.clog_le_of_le_pow (Nat.size_le.mp h).le
  unfold sampleBound CoordinateDraw.ops sampleMax
  gcongr

theorem test_le {p b r R : ℕ} (hp : 1 < p) (width : p.size ≤ b) :
    testBound p r R ≤ testMax b r R := by
  have strong := (strongSteps_le p hp).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 30 width) 20)
  unfold testBound witnessBound testMax
  gcongr
  apply sample_le ((Nat.size_le_size (Nat.sub_le p 1)).trans width)

def ofInput (a : Input) (ell : ℚ) (w : Window) (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload) :
    let Y := primeSearchLower a.B ell
    let T := primeTrials a.n Y
    SearchLimits w a.n a.S Y (mrRounds a.n T) T := by
  let Y := primeSearchLower a.B ell
  let T := primeTrials a.n Y
  let x := a.n+a.S+payloadBits a+2
  have base : 2 ≤ x := by dsimp [x]; omega
  have pay : primeBits a ≤ payloadBits a := by unfold payloadBits; omega
  have hh : h a.n ≤ payloadBits a := by
    have width := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
    unfold payloadBits bootstrapBits; omega
  have bits := candidate_width a he (p := 2*Y) le_rfl
  have ab : addressBits (2*Y)+1 ≤ x := by change (2*Y).size+1 ≤ x; dsimp [x]; omega
  have nh : a.n+h a.n+12 ≤ 6*x := by dsimp [x]; omega
  have tb : T ≤ 36*x^4 := by
    change ((a.n+h a.n+12)*(addressBits (2*Y)+1))^2 ≤ _
    calc _ ≤ ((6*x)*x)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul nh ab) 2
         _ = _ := by ring
  have x4 : x^4 ≤ x^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have x1 : x ≤ x^6 := Nat.le_self_pow (by decide) x
  have one : 1 ≤ x^6 := Nat.one_le_pow _ _ (by omega)
  have nle : a.n ≤ x := by dsimp [x]; omega
  have st : stdWidth a = 100*x^6 := rfl
  have hs := fit.2
  have room := fit.1; have above := w.above
  have Tsize : addressBits T ≤ T := Nat.size_le.mpr Nat.lt_two_pow_self
  have fee : mrRounds a.n T ≤ w.width := by unfold mrRounds; omega
  have paid := payload_fits_word a
  refine ⟨primeSearchLower_ge_two ..,by omega,(2*Y).size,fun _ h => Nat.size_le_size h,
    ?_,fun p hp hb => candidate_space a w he fit hp hb,fun m hm hb => draw_width a w he fit hm hb 0,?_,?_⟩
  · intro p hb
    change p.size ≤ w.width+addressBits (max w.hi 0)+2
    have := candidate_width a he hb; omega
  · change (mrRounds a.n T).size ≤ w.width+addressBits (max w.hi 0)+2
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega : mrRounds a.n T ≤ _)
  · change T.size ≤ w.width+addressBits (max w.hi 0)+2
    change T.size ≤ T at Tsize; omega

end SearchLimits
end LinftySVP.Layered.Main.Impl.Prime
