import LinftySVP.Layered.Impl.ReduceBasis.Normalize

/-! Fixed normalized rational arithmetic kernels for GS, MV13 scores and the
dual. Each reads two canonical pairs; register pair 10/11 receives the result.
A zero divisor follows Lean's total rational division convention. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Rational
open Algorithm Structured Kit

inductive Kind | add | sub | mul | div

def Kind.value (op : Kind) (x y : ℚ) := match op with
  | .add => x+y | .sub => x-y | .mul => x*y | .div => x/y

private def Kind.raw (op : Kind) (x y : ℚ) : ℤ × ℤ := match op with
  | .add => (x.num*y.den + y.num*x.den, (x.den : ℤ)*y.den)
  | .sub => (x.num*y.den - y.num*x.den, (x.den : ℤ)*y.den)
  | .mul => (x.num*y.num, (x.den : ℤ)*y.den)
  | .div => (x.num*y.den, (x.den : ℤ)*y.num)

private def Kind.ops : Kind → Ops
  | .add => [.mul 20 10 13,.mul 22 12 11,.add 20 20 22,.mul 21 11 13]
  | .sub => [.mul 20 10 13,.mul 22 12 11,.sub 20 20 22,.mul 21 11 13]
  | .mul => [.mul 20 10 12,.mul 21 11 13]
  | .div => [.mul 20 10 13,.mul 21 11 12]

def code (op : Kind) : Text := .seq (block op.ops) Normalize.code

structure Pair (m : Memory) (r : ℕ) (x : ℚ) : Prop where
  num : m r=x.num
  den : m (r+1)=(x.den : ℤ)

structure Width (x : ℚ) (B : ℕ) : Prop where
  num : bits x.num ≤ B
  den : bits (x.den : ℤ) ≤ B

private theorem raw_value (op : Kind) (x y : ℚ) :
    (((op.raw x y).1 : ℚ)/(op.raw x y).2) = op.value x y := by
  have dx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have dy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have nx : (x.num : ℚ) = x*x.den := (div_eq_iff dx).mp (Rat.num_div_den x)
  have ny : (y.num : ℚ) = y*y.den := (div_eq_iff dy).mp (Rat.num_div_den y)
  cases op <;> simp only [Kind.raw,Kind.value,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,nx,ny]
  · field_simp
  · field_simp
  · field_simp
  · by_cases zero : y=0
    · simp [zero]
    · field_simp [zero]

private theorem raw_widths (op : Kind) (x y : ℚ) {B : ℕ} (hx : Width x B) (hy : Width y B) :
    bits (op.raw x y).1 ≤ 2*B+1 ∧ bits (op.raw x y).2 ≤ 2*B+1 := by
  have prod {a b : ℤ} (ha : bits a ≤ B) (hb : bits b ≤ B) : bits (a*b) ≤ 2*B :=
    (Random.bits_mul_le ..).trans (by omega)
  have p := prod hx.num hy.den
  have q := prod hy.num hx.den
  have n := prod hx.num hy.num
  have d := prod hx.den hy.den
  have r := prod hx.den hy.num
  have add := Random.bits_add_le _ _ p q
  have sub := Random.bits_sub_le _ _ p q
  cases op <;> simp only [Kind.raw] <;> omega

private theorem prepare {w : Window} {m : Memory} (op : Kind) (x y : ℚ) {B : ℕ}
    (xp : Pair m 10 x) (yp : Pair m 12 y) (hx : Width x B) (hy : Width y B)
    (room : 256 < w.hi) (wide : 2*B+1 ≤ (w.env 0).width) :
    let z := evalBlock op.ops m
    Steps w (block op.ops) m z op.ops.length ∧ SameOutside {20,21,22} m z ∧
      z 20=(op.raw x y).1 ∧ z 21=(op.raw x y).2 := by
  obtain ⟨xn,xd⟩ := xp
  obtain ⟨yn,yd⟩ := yp
  change m 11=(x.den : ℤ) at xd
  change m 13=(y.den : ℤ) at yd
  obtain ⟨xnW,xdW⟩ := hx
  obtain ⟨ynW,ydW⟩ := hy
  have xD : addressBits x.den ≤ B := xdW
  have yD : addressBits y.den ≤ B := ydW
  have p := Random.bits_mul_le x.num (y.den : ℤ)
  have q := Random.bits_mul_le y.num (x.den : ℤ)
  have safe : safeBlock w op.ops m := by
    cases op <;> simp [Kind.ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      operands,memoryAddresses,Finsupp.update_apply,xn,xd,yn,yd] <;> omega
  have touched : writesIn {20,21,22} op.ops m := by
    cases op <;> simp [Kind.ops,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  cases op <;> simp [Kind.ops,Kind.raw,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xn,xd,yn,yd]

theorem run {w : Window} {m : Memory} (op : Kind) (x y : ℚ) (B : ℕ)
    (xp : Pair m 10 x) (yp : Pair m 12 y) (hx : Width x B) (hy : Width y B)
    (room : 256 < w.hi) (wide : 2*B+1 ≤ (w.env 0).width) :
    ∃ t k, Steps w (code op) m t k ∧ k ≤ 68+60*B ∧ SameOutside Normalize.writes m t ∧
      Pair t 10 (op.value x y) ∧ Width (op.value x y) (2*B+1) := by
  obtain ⟨raw,rf,num,den⟩ := prepare op x y xp yp hx hy room wide
  obtain ⟨np,dp⟩ := raw_widths op x y hx hy
  obtain ⟨t,k,norm,charge,frame,n,d,wn,wd⟩ := Normalize.run _ _ num den (2*B+1) np dp (by omega) room wide
  rw [raw_value] at n d
  have len : op.ops.length ≤ 4 := by cases op <;> decide
  exact ⟨t,_,raw.seq norm,by omega,(rf.mono (show {20,21,22} ⊆ Normalize.writes by decide)).trans frame,
    ⟨n,d⟩,⟨n ▸ wn,d ▸ wd⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Rational
