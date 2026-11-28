import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerIterationV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Layers
open Algorithm Structured Kit C5 ArrayKernel MV

noncomputable def repeatSteps {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n : ℕ) : ℕ → Model r → ℕ
  | 0,_ => 3
  | k+1,st => 3+iterationSteps B V p s vp tb n k st+
      (if (test B st).out then 3 else repeatSteps B V p s vp tb n k (after B V k st))

noncomputable def repeatWords {m r} (B : Mat m (r+1)) (V : List (Coeff r)) : ℕ → Model r → ℕ
  | 0,_ => 1
  | k+1,st => max (max 1 (k+1).size) (max (iterationWords B V k st)
      (if (test B st).out then 1 else repeatWords B V k (after B V k st)))

def initial {m r} (B : Mat m (r+1)) (n ops pk : ℕ) : Model r :=
  ⟨0,Array.replicate n none,ops+4*n+arithmeticFee (width B),max pk (width B)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Layers
