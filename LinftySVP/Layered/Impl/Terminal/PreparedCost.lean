import LinftySVP.Layered.Impl.Terminal.PreparedLabels
import LinftySVP.Layered.Impl.Gamma.SuccessFee

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit

theorem modulus_size {a : Input} {r : Reduction} {d : GridData a.n} {z xs ys}
    (dom : TerminalAt r a d z xs ys) : d.gamma.p.size ≤ primeBits a := by
  obtain ⟨⟨ell,he,g,⟨g₀,⟨p,accepted,gen⟩,red⟩,root⟩,_,_⟩ := dom
  obtain ⟨A,_,rfl,_⟩ := reduced_return red
  obtain ⟨rfl,_⟩ := root_return root
  change g₀.p.size ≤ _
  rw [gamma_prime_tag gen]
  exact prime_bits a he accepted

def inputFuel (a : Input) := 1000*(a.n+1)^5+30*primeBits a

theorem prep_fuel_input {a : Input} {r : Reduction} {d : GridData a.n} {z xs ys}
    (dom : TerminalAt r a d z xs ys) : prepFuel a.n d.gamma.p+20 ≤ inputFuel a := by
  have grow (n p : ℕ) : prepFuel n p+20 ≤ 1000*(n+1)^5+30*p.size := by
    unfold prepFuel MatrixFill.detFuel; ring_nf; omega
  exact (grow _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (modulus_size dom)) _)

theorem prepare_price (a : Input) : 8*inputFuel a ≤ overhead a.n a.S := by
  let X := a.X
  have p : 0<X := a.positive
  have n : a.n+1 ≤ X := by dsimp [X,Input.X]; omega
  have size : primeBits a ≤ 10^26*X^94 := Gamma.Success.primeBits_le a
  have dim := (Nat.pow_le_pow_left n 5).trans (Nat.pow_le_pow_right p (by decide : 5 ≤ 128))
  have U := Nat.pow_le_pow_right p (by decide : 94 ≤ 128)
  change 8*(1000*(a.n+1)^5+30*primeBits a) ≤ 10^60*X^128
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Directory
