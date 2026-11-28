import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChildFeeV2

/-! Two bridges for the layer assembly. The lower VEnum's CVP and loop work
together with the setup fee are exactly its frozen `enumerate` work, and its
remaining table and movement terms fit the reserve that `layer_motion_credit`
already books on the upper insertion fold, leaving `44·2^r−17−5r`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem Enum.enumerate_split {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    (C5.cvp B V t).work+(C5.enumerateLoop B V t (2^d) (Enum.seedTable (C5.cvp B V t).out)).work+Enum.setupFee d=
      (C5.enumerate B V t).work := by
  simp only [Run.work,CVP.calls_nil,Enum.loop_calls,List.map_nil,List.sum_nil,Nat.add_zero] at *
  rw [Enum.model B V t]
  simp only
  rw [Enum.from_model B V t (C5.cvp B V t).out]
  simp [Enum.enumeration]
  omega

theorem Layer.extra_in_motion (r : ℕ) :
    Enum.extraFee r+(17+5*r) ≤ ((5+9*2^r)+(6+(19+11*r)*2^r)+(6+14*(2*2^r)))+((20+20*r)+(40+11*r)*2^r) := by
  have big : r<2^r := Nat.lt_two_pow_self
  unfold Enum.extraFee
  ring_nf
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
