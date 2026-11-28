import LinftySVP.Layered.Impl.Prime.Power

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

/-- Operand of the actual two-register power convention. Immediate values
appear only at the fixed literal sites in Prepare.code. -/
inductive Argument where
  | reg (r : Reg)
  | lit (n : ℕ)

private def Argument.load (a : Argument) (d : Reg) : Text :=
  match a with | .reg r => move d r | .lit n => .atom (.const d n)

def Argument.value (a : Argument) (m : Memory) : ℤ := match a with | .reg r => m r.val | .lit n => n

def Argument.away (a : Argument) (d : Reg) : Prop := match a with | .reg r => r ≠ d | .lit _ => True

def powerCall (b e : Argument) (dst : Reg) : Text := sequence [b.load 40,e.load 41,power,move dst 42]

private theorem load_arg {w : Window} (a : Argument) (dst : Reg) (m : Memory) (bankRoom : 256 < w.hi)
    (zero : m 5 = 0) (word : bits (a.value m) ≤ (w.env 0).width) :
    Steps w (a.load dst) m (m.update dst.val (a.value m)) 1 := by
  have dd := dst.isLt
  cases a with
  | lit n =>
    simpa [Argument.load,Argument.value,Named.Op.lower,bank,Op.eval] using (Steps.atom (m := m) (w := w)
      (.const dst (n : ℤ)) (by intro j; simp [Named.Op.lower]) (by
        have width : addressBits n ≤ (w.env 0).width := word
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,width]; omega))
  | reg r =>
    have rr := r.isLt
    have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    have wr : bits (m r.val) ≤ (w.env 0).width := word
    simpa [Argument.load,Argument.value,move,Named.Op.lower,bank,Op.eval,zero] using
      (Steps.atom (m := m) (w := w) (.add dst r 5) (by intro j; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero,wr,w0]; omega))

theorem powerCall_path {w : Window} (B E : Argument) (dst : Reg) (b e : ℕ) (m : Memory)
    (bankRoom : 256 < w.hi) (apart : E.away 40) (bp : 1 ≤ b) (zero : m 5 = 0) (two : m 4 = 2)
    (base : B.value m = b) (exp : E.value m = e) (bw : bits (b : ℤ) ≤ (w.env 0).width)
    (ew : bits (e : ℤ) ≤ (w.env 0).width) (pw : bits ((b^e : ℕ) : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (powerCall B E dst) m u k ∧ k ≤ 9*e.size+7 ∧
      SameOutside (insert dst.val powerCells) m u ∧ u dst.val = ((b^e : ℕ) : ℤ) := by
  let x := m.update 40 (B.value m)
  have first := load_arg B 40 m bankRoom zero (base ▸ bw)
  have old : E.value x = e := by
    cases E with
    | lit n => exact exp
    | reg r =>
      change r ≠ 40 at apart
      have ne : r.val ≠ 40 := fun he => apart (Fin.ext he)
      simpa [Argument.value,x,Finsupp.update_apply,ne] using exp
  let y := x.update 41 (E.value x)
  have next := load_arg E 41 x bankRoom (by simp [x,Finsupp.update_apply,zero]) (old ▸ ew)
  have frame : SameOutside powerCells m y :=
    ((SameOutside.refl _ m).update (a := 40) (by decide) _).update (a := 41) (by decide) _
  obtain ⟨v,j,loop,bound,keep,out⟩ := power_path b e y bankRoom bp pw ew
    ((frame 4 (by decide)).trans two) (by simp [y,x,Finsupp.update_apply,base])
    (by simp [y,old])
  have zero' := (keep 5 (by decide)).trans ((frame 5 (by decide)).trans zero)
  let u := v.update dst.val (v 42)
  have leave := load_arg (.reg 42) dst v bankRoom zero' (by change bits (v 42) ≤ _; rw [out]; exact pw)
  exact ⟨u,_,first.seq (next.seq (loop.seq (leave.seq (Steps.skip w u)))),by omega,
    ((frame.trans keep).mono (Finset.subset_insert ..)).update (Finset.mem_insert_self ..) _,
    by simpa [u] using out⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
