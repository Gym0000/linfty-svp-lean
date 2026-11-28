import LinftySVP.Layered.Impl.ReduceBasis.DotProduct
import LinftySVP.Layered.Impl.ReduceBasis.Rounding

/-! Full coefficient computation on a residual vector and a stored GS
vector. Both dot products, the normalized division and signed rounding are
RAM executions. The two physical view descriptors are restored. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Coefficient
open Algorithm Structured Kit Preprocessing

private def save : Ops := [.const 105 0,.add 106 90 105,.add 107 91 105,.add 108 10 105,
  .add 109 11 105,.add 90 92 105,.add 91 93 105]
private def restore : Ops := [.add 12 10 105,.add 13 11 105,.add 10 108 105,.add 11 109 105,
  .add 90 106 105,.add 91 107 105]
def code : Text := .seq DotProduct.code (.seq (block save) (.seq DotProduct.code
  (.seq (block restore) (.seq (Rational.code .div) Rounding.code))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Coefficient
