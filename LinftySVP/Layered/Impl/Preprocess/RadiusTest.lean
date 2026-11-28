import LinftySVP.Layered.Impl.Preprocess.RadiusMatrix
import LinftySVP.Layered.Impl.Preprocess.Basis

/-! Read the returned basis on every live branch, compare the exact rational
radius to Fmax, and publish the Gamma or basis-stop packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess
open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped Classical BigOperators

namespace Radius

def startRadius : Ops :=
  [.add 36 15 5,.add 36 36 9,.add 37 5 10,.const 38 0,.const 39 1,.mul 43 5 12]

private def coefficient : Ops :=
  [.mul 55 5 5,.mul 55 55 5,.add 56 5 9,.mul 55 55 56,.const 56 8,.mul 55 55 56]
private def threshold : Ops :=
  [.sub 56 14 12,.load 57 56,.add 56 56 9,.load 58 56,.mul 57 57 55]
private def difference : Ops := [.mul 59 38 58,.mul 57 57 39,.sub 59 59 57]

def limitTest : Text := .seq (block coefficient) (.seq (block threshold) (block difference))
def scanRadius : Text := .seq headers (.seq (block startRadius) (.seq scanMatrix limitTest))

def coeff (n : ℕ) : ℤ := (n : ℤ)*n*n*(n+1)*8

def limitFraction (n : ℕ) (ell : ℚ) : Fraction := ⟨ell.num*coeff n,ell.den,ell.den_pos⟩

theorem limit_value (n : ℕ) (ell : ℚ) : (limitFraction n ell).value = fmax n ell := by
  simp only [limitFraction,Fraction.value,Int.cast_mul,Int.cast_natCast,coeff,Int.cast_add,
    Int.cast_one,Int.cast_ofNat,fmax_default]
  calc
    _ = ((ell.num : ℚ)/ell.den) * ((n : ℚ)*n*n*(n+1)*8) := by ring
    _ = _ := by rw [Rat.num_div_den ell]; ring

theorem radius_width (a : Input) : (a.n+3)*(reductionBits a+1)+1 ≤ stdWidth a := by
  let x := widthBase a
  have hx : 2 ≤ x := by unfold x widthBase; omega
  have hn : a.n+3 ≤ 2*x := by unfold x widthBase; omega
  have p : 1 ≤ x^3 := Nat.one_le_pow _ _ (by omega)
  have s : 60*x^3+1 ≤ 61*x^3 := by omega
  change (a.n+3)*(60*x^3+1)+1 ≤ 100*x^6
  have q := Nat.mul_le_mul hn s
  have q' : 2*x*(61*x^3) = 122*x^4 := by ring
  rw [q'] at q
  have xx : 2*x^4 ≤ x^6 := calc
    _ ≤ x^2*x^4 := Nat.mul_le_mul_right _ (by nlinarith only [hx])
    _ = _ := by ring
  have z : 1 ≤ x^4 := Nat.one_le_pow _ _ (by omega)
  omega

private theorem coeff_width {a : Input} : (payloadBits a+4*a.n+5) ≤ reductionBits a := by
  let x := widthBase a
  have h : payloadBits a+4*a.n+5 ≤ 5*x := by unfold x widthBase; omega
  have p : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have q := Nat.mul_le_mul_left 5 p
  change _ ≤ 60*x^3
  omega

theorem limit_width (a : Input) {ell : ℚ} (h : WordBound a (wordsQ ell)) :
    (limitFraction a.n ell).width (reductionBits a) := by
  have n : bits (a.n : ℤ) ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
  have s : bits ((a.n : ℤ)+1) ≤ a.n+1 := by
    rw [show (a.n : ℤ)+1 = ((a.n+1 : ℕ) : ℤ) by omega]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have b₁ := Random.bits_mul_le (a.n : ℤ) a.n
  have b₂ := Random.bits_mul_le ((a.n : ℤ)*a.n) a.n
  have b₃ := Random.bits_mul_le ((a.n : ℤ)*a.n*a.n) (a.n+1)
  have b₄ := Random.bits_mul_le ((a.n : ℤ)*a.n*a.n*(a.n+1)) 8
  have wb : bits (coeff a.n) ≤ 4*a.n+5 := by
    unfold coeff
    have e : bits (8:ℤ) = 4 := rfl
    omega
  have hm := h ell.num (by simp [wordsQ])
  have hd := h (ell.den : ℤ) (by simp [wordsQ])
  have wide := coeff_width (a := a)
  refine ⟨(Random.bits_mul_le _ _).trans (by omega),by change bits (ell.den : ℤ) ≤ _; omega⟩

theorem read_ell (x : Call) {m : Memory} (p : PacketData x.w x.request.payload m) :
    PairAt m x.ellPtr x.ell := by
  have a := (x.payload_reads (read_packet p)).2.1
  rw [wordsQ,read_cons,read_cons] at a
  exact ⟨a.1,a.2.1⟩

private theorem widthCoefficients (a : Input) :
    addressBits a.n ≤ a.n ∧ bits ((a.n : ℤ)*a.n) ≤ 2*a.n ∧
    bits ((a.n : ℤ)*a.n*a.n) ≤ 3*a.n ∧ bits ((a.n : ℤ)+1) ≤ a.n+1 ∧
    bits ((a.n : ℤ)*a.n*a.n*(a.n+1)) ≤ 4*a.n+1 ∧ bits (coeff a.n) ≤ 4*a.n+5 := by
  have n : addressBits a.n ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
  have n' : bits (a.n : ℤ) ≤ a.n := n
  have p : bits ((a.n : ℤ)+1) ≤ a.n+1 := by
    rw [show (a.n : ℤ)+1 = ((a.n+1 : ℕ) : ℤ) by omega]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have b₁ := Random.bits_mul_le (a.n : ℤ) a.n
  have b₂ := Random.bits_mul_le ((a.n : ℤ)*a.n) a.n
  have b₃ := Random.bits_mul_le ((a.n : ℤ)*a.n*a.n) (a.n+1)
  have b₄ := Random.bits_mul_le ((a.n : ℤ)*a.n*a.n*(a.n+1)) 8
  have e : bits (8:ℤ) = 4 := rfl
  unfold coeff
  exact ⟨n,by omega,by omega,p,by omega,by omega⟩

local macro "radius_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,safeBlock,safeOp,writesIn,evalBlock,Named.Op.lower,
    bank,Op.instruction,Op.eval,Op.writeAddress,memoryAddresses,operands,Finsupp.update_apply, *] <;> omega)

theorem limit_run (x : Call) {m : Memory} {acc : Fraction} {P : ℕ}
    (head : HeaderData x m) (s : acc.atRegs m 38) (wa : acc.width P)
    (e : PairAt m x.ellPtr x.ell) (ew : WordBound x.a (wordsQ x.ell))
    (fit : P+reductionBits x.a+1 ≤ (x.w.env 0).width)
    (cap : x.gammaPtr < x.w.hi) :
    ∃ u, Steps x.w limitTest m u 14 ∧ SameOutside {55,56,57,58,59} m u ∧
      u 59 = acc.diff (limitFraction x.a.n x.ell) := by
  have above := x.w.above
  have lo : 257 < x.ellPtr := by unfold Call.ellPtr; omega
  have live : 257 < x.w.hi := by unfold Call.gammaPtr at cap; omega
  have dim := head.dim
  have one := head.one
  obtain ⟨c1,c2,c3,c4,c5,c6⟩ := widthCoefficients x.a
  have wide := coeff_width (a := x.a)
  have w1 : bits 1 ≤ (x.w.env 0).width := addrWord x.w (a := 1) (by omega)
  have w2 : bits 2 ≤ (x.w.env 0).width := addrWord x.w (a := 2) (by omega)
  have w8 : bits 8 ≤ (x.w.env 0).width := addrWord x.w (a := 8) (by omega)
  have pg : addressBits x.gammaPtr ≤ (x.w.env 0).width := addrWord x.w cap.le
  have pe : addressBits x.ellPtr ≤ (x.w.env 0).width := addrWord x.w (a := x.ellPtr) (by unfold Call.gammaPtr at cap; omega)
  have pe' : addressBits (x.ellPtr+1) ≤ (x.w.env 0).width := addrWord x.w (a := x.ellPtr+1) (by unfold Call.gammaPtr at cap; omega)
  have n1 : addressBits x.ell.den ≤ payloadBits x.a := ew (x.ell.den : ℤ) (by simp [wordsQ])
  have n2 := ew x.ell.num (by simp [wordsQ])
  have gamma_eq : (x.gammaPtr : ℤ)-2 = (x.ellPtr : ℤ) := by unfold Call.gammaPtr; omega
  have ell_add : (x.ellPtr : ℤ)+1 = ((x.ellPtr+1 : ℕ) : ℤ) := by omega
  let a := evalBlock coefficient m
  have first : safeBlock x.w coefficient m := by unfold coefficient; radius_eval
  have wa₁ : SameOutside {55,56,57,58,59} m a := evalBlock_frame (by unfold coefficient; radius_eval)
  have coef : a 55 = coeff x.a.n := by unfold a coefficient coeff; radius_eval
  have cg := (wa₁ 14 (by decide)).trans head.gamma
  have co := (wa₁ 9 (by decide)).trans one
  have ct := (wa₁ 12 (by decide)).trans head.two
  have ce := (wa₁ x.ellPtr (by simp; omega)).trans e.1
  have cden := (wa₁ (x.ellPtr+1) (by simp; omega)).trans e.2
  let b := evalBlock threshold a
  have second : safeBlock x.w threshold a := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,threshold,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,cg,co,ct,ce,cden,coef,gamma_eq,ell_add,
      show x.ellPtr ≠ 56 by omega,show x.ellPtr+1 ≠ 56 by omega,show x.ellPtr+1 ≠ 57 by omega]
    <;> omega
  have wa₂ : SameOutside {55,56,57,58,59} a b := evalBlock_frame (by unfold threshold; radius_eval)
  have kNum : b 57 = (limitFraction x.a.n x.ell).num := by
    unfold b threshold limitFraction
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cg,co,ct,
      ce,cden,coef,gamma_eq,ell_add,show x.ellPtr ≠ 56 by omega,
      show x.ellPtr+1 ≠ 56 by omega,show x.ellPtr+1 ≠ 57 by omega]
  have kDen : b 58 = (limitFraction x.a.n x.ell).den := by
    unfold b threshold limitFraction
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cg,co,ct,
      ce,cden,coef,gamma_eq,ell_add,show x.ellPtr ≠ 56 by omega,
      show x.ellPtr+1 ≠ 56 by omega,show x.ellPtr+1 ≠ 57 by omega]
  have ka := wa₁.trans wa₂
  have aNum := (ka 38 (by decide)).trans s.1
  have aDen : b 39 = (acc.den : ℤ) := (ka 39 (by decide)).trans s.2
  have mNum := (limit_width x.a ew).1
  have mDen : addressBits (limitFraction x.a.n x.ell).den ≤ reductionBits x.a := (limit_width x.a ew).2
  have sNum := wa.1
  have sDen : addressBits acc.den ≤ P := wa.2
  have sDen' : bits (acc.den : ℤ) ≤ P := wa.2
  have wm₁ : bits (acc.num*((limitFraction x.a.n x.ell).den : ℤ)) ≤ P+reductionBits x.a :=
    (Random.bits_mul_le ..).trans (Nat.add_le_add sNum mDen)
  have wm₂ : bits ((limitFraction x.a.n x.ell).num*(acc.den : ℤ)) ≤ P+reductionBits x.a :=
    (Random.bits_mul_le ..).trans (by have := Nat.add_le_add mNum sDen'; omega)
  have third : safeBlock x.w difference b := by unfold difference; radius_eval
  let u := evalBlock difference b
  have wa₃ : SameOutside {55,56,57,58,59} b u := evalBlock_frame (by unfold difference; radius_eval)
  refine ⟨u,(Steps.block _ first).seq ((Steps.block _ second).seq (Steps.block _ third)),
    ka.trans wa₃,?_⟩
  unfold u difference Fraction.diff
  radius_eval

theorem start_radius_run (x : Call) {m : Memory} (h : HeaderData x m)
    (cap : x.basisPtr+1+2*x.a.n+x.a.n*(2*x.a.n) ≤ x.w.hi) :
    let u := evalBlock startRadius m
    Steps x.w (block startRadius) m u 6 ∧ SameOutside {36,37,38,39,43} m u ∧
      MatrixCursor u (x.basisPtr+1) x.a.n x.a.n ∧ Fraction.zero.atRegs u 38 := by
  have above := x.w.above
  have bh : x.w.ptr < x.basisPtr := by unfold Call.basisPtr Call.gammaPtr Call.ellPtr; omega
  have n : addressBits x.a.n ≤ (x.w.env 0).width := addrWord x.w (by omega)
  have d : addressBits (x.gammaPtr+1) ≤ (x.w.env 0).width := addrWord x.w (by unfold Call.basisPtr at cap; omega)
  have p : addressBits x.basisPtr ≤ (x.w.env 0).width := addrWord x.w (a := x.basisPtr) (by omega)
  have z : bits 0 ≤ (x.w.env 0).width := Nat.zero_le _
  have o : bits 1 ≤ (x.w.env 0).width := addrWord x.w (a := 1) (by omega)
  have t : bits 2 ≤ (x.w.env 0).width := addrWord x.w (a := 2) (by omega)
  have ptrEq : ((x.gammaPtr+1 : ℕ) : ℤ)+(x.a.n : ℤ) = (x.basisPtr : ℤ) := by
    unfold Call.basisPtr
    omega
  have dim := h.dim
  have digit := h.digits
  have one := h.one
  have zero := h.zero
  have two := h.two
  have safe : safeBlock x.w startRadius m := by unfold startRadius; radius_eval
  have w : writesIn {36,37,38,39,43} startRadius m := by unfold startRadius; radius_eval
  refine ⟨Steps.block _ safe,evalBlock_frame w,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    unfold startRadius
    try dsimp [Fraction.zero]
    radius_eval

theorem scan_space (x : Call) (fits : x.Fits) :
    x.basisPtr+1+2*x.a.n+x.a.n*(2*x.a.n) ≤ x.w.hi := by
  have p : x.spill+4*page x.a.n x.a.S ≤ x.w.hi := fits.1
  have pg := packet_capacity x.a.n x.a.S
  have p' : 2*x.a.n ≤ packetPadding x.a.n x.a.S := by unfold packetPadding; omega
  have bk := x.spill_end
  have len : x.matrixLen = 1+x.a.n*(2*x.a.n) := by unfold Call.matrixLen; ring
  omega

end Radius
end LinftySVP.Layered.Main.Impl.Preprocess
