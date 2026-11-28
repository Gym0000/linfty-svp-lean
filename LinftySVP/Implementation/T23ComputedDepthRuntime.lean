import LinftySVP.Implementation.T23ComputedDepthMath

/-! Fixed ordinary integer instructions compute the least T19 depth. The loop
tests a signed cross-product difference, multiplies its two positive sides by
19 and20, and increments the actual output cell163. Input is only n in160;
old depth, products, scratch and the complete retained caller are arbitrary. -/

noncomputable section
namespace LinftySVP.Implementation.T23ComputedDepth
open Algorithm Algorithm.Structured Algorithm.Constructors.Expressions

def placedWidth (n B limit : ℕ) := 32*valueWidth n B+addressBits limit+120

end LinftySVP.Implementation.T23ComputedDepth
