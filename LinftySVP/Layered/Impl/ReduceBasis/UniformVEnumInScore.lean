import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin
import LinftySVP.Layered.Impl.ReduceBasis.MVScorePath

/-! Window execution of the squared residual norm `scoreCode tr zr` with a
general (possibly null) target pointer, at operand width `originWords`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option linter.unusedSimpArgs false

/-- Runs plus the functional rule of the same text. -/
theorem FragW.ofRunsSpec {t D P Q T X}
    (runs : ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → ∃ v k, Steps w t u v k)
    (spec : SlideMemory.PhysicalRule t D P Q) : FragW t D P Q T X := fun w a b u hu => by
  obtain ⟨v,k,st⟩ := runs w a b u hu
  obtain ⟨v',ref,fr,out⟩ := spec u hu
  obtain rfl : v=v' := ref.memory st
  exact ⟨v,k,st,fr,out⟩

theorem getQW (dst base i : R) (p j T X : ℕ) (q : ℚ) (dn : (dst+1).val=dst.val+1) (dh : 49<dst.val)
    (bh : 49<base.val) (cap : 257 ≤ T) (room : p=0 ∨ p+2*j+2 ≤ T) (addrW : T.size ≤ X)
    (qW : Rational.Width q X) (oneX : 1 ≤ X) (P : Memory → Prop)
    (bp : ∀ u, P u → u base.val=(p : ℤ)) (ix : ∀ u, P u → u i.val=(j : ℤ)) (one : ∀ u, P u → u 45=1)
    (stored : ∀ u, P u → (p=0 ∧ q=0) ∨ (257<p ∧ Rational.Pair u (p+2*j) q)) :
    FragW (getQ dst base i) (pairWrites dst) P (fun v => Rational.Pair v dst.val q) T X := by
  apply FragW.ofRunsSpec _ (fun u h => getQ_path dst base i u p j q dh dn (by omega) (bp u h) (ix u h) (one u h) (stored u h))
  intro w hT hX u h
  rcases Nat.eq_zero_or_pos p with rfl|pos
  · have addr : 256<w.hi := by omega
    have b0 : u base.val=0 := by simpa using bp u h
    exact ⟨_,_,Steps.ifFalse (by rw [b0]; decide) addr (by rw [b0]; exact Nat.zero_le _)
      (UniformPrepared.zeroPairSteps dst u (by omega) (oneX.trans hX))⟩
  · have hp : 257<p := (stored u h).elim (fun h0 => absurd h0.1 (by omega)) And.left
    obtain ⟨v,k,st,_⟩ := UniformPrepared.getQIn dst base i p j T X q dn dh bh hp (by omega) addrW qW w ⟨hT,hX⟩ u
      ⟨bp u h,ix u h,one u h,(stored u h).elim (fun h0 => absurd h0.1 (by omega)) And.right⟩
    exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
