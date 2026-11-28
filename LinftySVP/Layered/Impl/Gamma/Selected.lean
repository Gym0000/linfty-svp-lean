import LinftySVP.Layered.Impl.Gamma.Success

/-! Select the mathematical pivot of the actual positive rank and consume
it in the certified physical continuation. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma.Success
open Algorithm Structured Model Kit

theorem success_run (bound : GammaWordsBound) {a : Input} {w : Window} {p : ℕ} {ell : ℚ} {m : Memory}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p) (two : 2 ≤ p)
    (fits : stdWidth a ≤ w.width) (pWidth : p.size ≤ payloadBits a)
    (space : scratchStart w a.n+a.n ≤ w.hi) (ready : Preparation.Ready a w p m)
    {z : ℤ} (read : m 239 = z) (pos : 0 < z)
    (sampled : z ∈ (Pilot.CoordinateDraw.model (p^a.n-1,attempts a.n (inputSize a.B))).value.support) :
    ∃ (u : Memory) (k : ℕ) (g : Model.Gamma a.n), Steps w code m u k ∧ k+1 ≤ fuel a p ∧
      SameOutside (footprint w) m u ∧ finish a.B p z = .ok g ∧
      PacketData w (answerWords gammaWords (.ok g)) u := by
  let choice := positive_pick (a := a) (p := p) (z := z) two pos sampled
  let rank := choice.choose
  have readyRank := choice.choose_spec
  have cast : (rank : ℤ) = z := readyRank.1
  have upper : rank ≤ p^a.n := readyRank.2.1
  have pick : finish a.B p z = .ok (result a p rank) := readyRank.2.2.1
  let j := readyRank.2.2.2.choose
  have pivot : Model.pivot (digits a.n p rank) = some j := readyRank.2.2.2.choose_spec
  have support : Except.ok (result a p rank) ∈ (Model.gamma a.B p).value.support :=
    supported_after a.B p z (.ok (result a p rank)) sampled pick
  let _ : NeZero p := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) two)⟩
  have cell : m 239 = (rank : ℤ) := read.trans cast.symm
  obtain ⟨u,i,run,gas,same,out⟩ :=
    ranked_run (rank := rank) (j := j) bound he hp fits pWidth space ready cell upper pivot support
  exact ⟨u,i,result a p rank,run,gas,same,pick,out⟩

end LinftySVP.Layered.Main.Impl.Gamma.Success
