import LinftySVP.Layered.Impl.Prime.Endpoint
import LinftySVP.Layered.Impl.Prime.BirdMath

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit
set_option maxHeartbeats 1200000

def inputFactors (a : Input) (ell : ℚ) : Factors :=
  ⟨a.n,h a.n,ell.den,ell.num.natAbs,denominator a.B,(integers a.B).det.natAbs⟩

private theorem growth_bits (a : Input) :
    (Bird.growth a).size ≤ 8*(a.n+a.S+payloadBits a+2) := by
  have x := Implementation.addressBits_mul_le (2*(a.n+1)) (Bird.unit a)
  have factor := Implementation.addressBits_mul_le 2 (a.n+1)
  have dim := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.n+1))
  have uu : addressBits (Bird.unit a) = 2*a.S+4 := by
    change (2^(2*a.S+3)).size = _; rw [Nat.size_pow]
  change (a.n+1).size ≤ a.n+1 at dim
  rw [show addressBits 2 = 2 by decide] at factor
  change addressBits (Bird.growth a) ≤ _
  change addressBits (a.n+1) ≤ a.n+1 at dim
  rw [uu] at x
  change addressBits (Bird.growth a) ≤ _ at x
  omega

private theorem det_bits (a : Input) :
    (integers a.B).det.natAbs.size ≤ 8*(a.n+a.S+payloadBits a+2)^2+1 := by
  let x := a.n+a.S+payloadBits a+2
  have last := Bird.iter_bound a (a.n-1) 0 a.valid.1 0 a.valid.1
  rw [Bird.last a] at last
  have sz := Nat.size_le_size last
  have d : a.n-1+1 ≤ x := by dsimp [x]; omega
  have b := Implementation.addressBits_pow_le (Bird.growth a) (a.n-1+1)
  have p := Nat.mul_le_mul d (growth_bits a)
  change addressBits (Bird.bound a (a.n-1)) ≤ _ at b
  change (integers a.B).det.natAbs.size ≤ addressBits (Bird.bound a (a.n-1)) at sz
  change (a.n-1+1)*addressBits (Bird.growth a) ≤ x*(8*x) at p
  rw [show x*(8*x) = 8*x^2 by ring] at p
  change _ ≤ 8*x^2+1; omega

open private den_size from LinftySVP.Layered.Impl.Prime.BirdMath

theorem input_factor_words (a : Input) (ell : ℚ) (w : Window) (width : stdWidth a ≤ w.width)
    (words : (Request.prime (a := a) ell).widthOK) :
    ∀ v ∈ (inputFactors a ell).words, bits (v : ℤ) ≤ (w.env 0).width := by
  let s := inputFactors a ell
  let x := a.n+a.S+payloadBits a+2
  have xpos : 2 ≤ x := by dsimp [x]; omega
  have dim : s.n ≤ x := by change a.n ≤ x; dsimp [x]; omega
  have denBits : s.den.size ≤ x := by
    have hk := words (ell.den : ℤ) (List.mem_append_right (wordsB a.B) (by simp [wordsQ]))
    change ell.den.size ≤ payloadBits a at hk; change ell.den.size ≤ x; dsimp [x]; omega
  have numBits : s.num.size ≤ x := by
    have hk := words ell.num (List.mem_append_right (wordsB a.B) (by simp [wordsQ]))
    change ell.num.natAbs.size ≤ payloadBits a at hk; change ell.num.natAbs.size ≤ x; dsimp [x]; omega
  have common : s.D.size ≤ x := (den_size a).trans (by dsimp [x]; omega)
  have det : s.determinant.size ≤ 8*x^2+1 := det_bits a
  have hheight : s.h ≤ x := by
    have h := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
    change Algorithm.h a.n ≤ x; dsimp [x,payloadBits,bootstrapBits]; omega
  have twoX : x ≤ x^2 := Nat.le_self_pow (by decide) x
  have six : x^2 ≤ x^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have one2 : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
  have fit : 100*x^6 ≤ (w.env 0).width := width.trans (by simp [Window.env]; omega)
  have mul (a b : ℕ) : (a*b).size ≤ a.size+b.size := Implementation.addressBits_mul_le a b
  have pow (b n : ℕ) : (b^n).size ≤ n*b.size+1 := Implementation.addressBits_pow_le b n
  have self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have base := mul 9 s.den; rw [show (9:ℕ).size = 4 by decide] at base
  have lhs : s.lhs.size ≤ 5*x^2+1 := by
    have h1 := pow (9*s.den) s.n
    have h2 := Nat.mul_le_mul dim (show (9*s.den).size ≤ 5*x by omega)
    change s.lhs.size ≤ _ at h1; rw [show x*(5*x) = 5*x^2 by ring] at h2; omega
  have part := mul s.lhs s.determinant
  have value : s.factor.size = 4*s.h+1 := Nat.size_pow
  have top : s.top.size ≤ (s.lhs*s.determinant).size+s.factor.size := mul _ _
  have p8 := mul 8 s.num; rw [show (8:ℕ).size = 4 by decide] at p8
  have right : s.rhs.size ≤ (8*s.num).size+s.D.size := mul _ _
  have bot := pow s.rhs s.n; change s.bot.size ≤ _ at bot
  have rm := Nat.mul_le_mul dim (show s.rhs.size ≤ 6*x by omega)
  rw [show x*(6*x) = 6*x^2 by ring] at rm
  have sum : (s.top+s.bot).size ≤ s.top.size+s.bot.size+1 := Implementation.MatrixParsing.addressBits_add_le .. 
  have sn := self s.n; have sh := self s.h; have sf := self (4*s.h)
  intro v hv
  change v ∈ s.words at hv; change v.size ≤ _
  simp only [Factors.words,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst v <;>
    first | omega | (change 0 ≤ _; omega) | (change 1 ≤ _; omega) | (change 2 ≤ _; omega) |
      (change 3 ≤ _; omega) | (change 4 ≤ _; omega)

theorem endpoint_for_input (a : Input) (ell : ℚ) (w : Window) (he : ell ∈ scaleGrid a.B a.valid.1)
    (room : 256 < w.hi) (width : stdWidth a ≤ w.width) (words : (Request.prime (a := a) ell).widthOK)
    (m : Memory) (state : (inputFactors a ell).Registers m) :
    ∃ u k, Steps w endpoint m u k ∧ k ≤ 18*a.n.size+9*(4*h a.n).size+45 ∧
      SameOutside endpointCells m u ∧ u 10 = primeSearchLower a.B ell := by
  have pos := scaleGrid_positive a.B a.valid.1 a.valid.2 he
  have num := Rat.num_pos.mpr pos
  obtain ⟨u,k,path,bound,frame,val⟩ := endpoint_path (inputFactors a ell) m state room ell.den_pos
    (by change 0 < ell.num.natAbs; omega) (denominator_pos a.B) (input_factor_words a ell w width words)
  exact ⟨u,k,path,bound,frame,val.trans (congrArg (fun z : ℕ => (z : ℤ)) (endpoint_eq a.B ell pos))⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
