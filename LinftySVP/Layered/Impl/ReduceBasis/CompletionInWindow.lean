import LinftySVP.Layered.Impl.ReduceBasis.Completion
import LinftySVP.Layered.Impl.ReduceBasis.BasisPacket
import LinftySVP.Layered.Proofs.C5.Slide

/-! Placement of completion at a reduceBasis packet break, and its share
of the mathematical install invocation that produced those coefficients. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
open Algorithm Structured Model Kit C5

theorem magnitude_size_of_words {d H : ℕ} (z : Coeff d) (one : 1≤H)
    (words : ∀ i, bits (z i)≤H) : (magnitude z).size≤H := by
  apply Nat.size_le.mpr
  apply Nat.lt_of_le_pred (by positivity)
  apply max_le
  · exact Nat.le_pred_of_lt (Nat.one_lt_two_pow (n := H) (by omega))
  · exact Finset.sup_le (fun i _ => Nat.le_pred_of_lt (Nat.size_le.mp (words i)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
