import LinftySVP.Layered.Impl.Gamma.Scalar
import LinftySVP.Layered.Impl.Grid.Integer

/-! Build the exact modulus and binary rejection width for a grid draw.
For period one the modulus is one and the bit count is zero. -/

namespace LinftySVP.Layered.Main.Impl.Grid.SampleRange
open Algorithm Structured Kit

def init : Ops := [.add 74 5 10]
def startBits : Ops := [.sub 70 75 9,.const 72 0,.const 73 2]
def code : Text := .seq (block init) (.seq (Gamma.Scalar.power 6 74 75) (.seq (block startBits) Gamma.Range.bitCount))
def writes : Finset ℕ := {70,72,73,74,75,ctl}

local macro "range_step" : tactic => `(tactic|
  simp [Gamma.Scalar.checked,writesIn,evalBlock,Named.Op.lower,bank,Op.instruction,
    Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    show ctl = 256 from rfl,show bits (0:ℤ)=0 from rfl, *] <;> omega)

theorem run {w : Window} {m : Memory} (n p B : ℕ) (positive : 0 < p) (room : 256 < w.hi)
    (two : 2 ≤ B) (fit : B ≤ (w.env 0).width) (wn : n.size ≤ B) (wp : p.size ≤ B)
    (powerWidth : (p^n).size ≤ B)
    (dim : m 5 = n) (radix : m 6 = p) (one : m 9 = 1) (zero : m 10 = 0) :
    ∃ u, Gamma.Charge.Steps w B code m u (5*n+5*Nat.clog 2 (p^n)+11) ∧
      SameOutside writes m u ∧ u 75 = ((p^n : ℕ) : ℤ) ∧ u 72 = (Nat.clog 2 (p^n) : ℕ) := by
  have Wn : addressBits n ≤ B := wn
  have zn : bits (0:ℤ) ≤ B := Nat.zero_le _
  have wu : bits (1:ℤ) ≤ B := by change 1 ≤ B; omega
  have wd : bits (2:ℤ) ≤ B := two
  have s := show Gamma.Scalar.checked w.hi B init m by unfold init; range_step
  have f : SameOutside writes m (evalBlock init m) :=
    evalBlock_frame (by unfold init writes; range_step)
  have cnt : evalBlock init m 74 = n := by unfold init; range_step
  obtain ⟨u,h,fr,val⟩ := Gamma.Scalar.power_run (base := 6) (exp := 74) (dst := 75)
    (by decide) (by decide) (by decide) (by decide) (by decide) positive room (by omega) fit
    wp wn powerWidth ((f 6 (by decide)).trans radix) cnt ((f 9 (by decide)).trans one)
  have out : u 75 = ((p^n : ℕ) : ℤ) := val
  have g := f.trans (fr.mono (by decide : Gamma.Scalar.powerWrites 74 75 ⊆ writes))
  have ou := (g 9 (by decide)).trans one
  have pos : 0 < p^n := pow_pos positive _
  have diff : ((p^n : ℕ) : ℤ)-1 = ((p^n-1 : ℕ) : ℤ) := by omega
  have wv : addressBits (p^n) ≤ B := powerWidth
  have powBits : bits ((p : ℤ)^n) ≤ B := by rw [← Nat.cast_pow]; exact powerWidth
  let z := evalBlock startBits u
  have sb := show Gamma.Scalar.checked w.hi B startBits u by unfold startBits; range_step
  have fb : SameOutside writes u z := evalBlock_frame (ops := startBits) (by unfold startBits writes; range_step)
  have xv : z 70 = ((p^n-1 : ℕ) : ℤ) := by unfold z startBits; range_step
  have cv : z 72 = 0 := by unfold z startBits; range_step
  have pv : z 75 = ((p^n : ℕ) : ℤ) := by unfold z startBits; range_step
  have xw : addressBits (p^n-1) ≤ B := (Nat.size_le_size (Nat.sub_le ..)).trans powerWidth
  have cw : addressBits (0+(p^n-1).size) ≤ B := by
    rw [Nat.zero_add]; exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans xw
  obtain ⟨v,read,rf,_,ans⟩ := Gamma.Scalar.bitCount (p^n-1) 0 xv cv ((fb 9 (by decide)).trans ou)
    (by (unfold z startBits; range_step)) room two fit xw cw
  have eq := Gamma.Range.clog_eq_size pos
  refine ⟨v,?_,(g.trans fb).trans (rf.mono (by decide)),(rf 75 (by decide)).trans pv,?_⟩
  · rw [eq,show 5*n+5*(p^n-1).size+11 = init.length+(5*n+4+(startBits.length+(5*(p^n-1).size+3))) by
        simp [init,startBits]; omega]
    exact (s.block fit).seq (h.seq ((sb.block fit).seq read))
  · simpa [eq] using ans

end LinftySVP.Layered.Main.Impl.Grid.SampleRange
