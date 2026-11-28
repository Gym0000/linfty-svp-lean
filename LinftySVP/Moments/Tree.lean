import LinftySVP.Algorithm.Leaf
import LinftySVP.Algorithm.Scales
import LinftySVP.Implementation.GridConstruction

/-!
# The finite, untruncated ideal binary tree

Depth counts upwards from the leaves. Every recursive call draws fresh private
randomness, including when two child cosets happen to coincide. All laws have
finite support; there is no list-size or work cutoff in this construction.
-/

noncomputable section

open scoped BigOperators NNReal ENNReal Classical

namespace LinftySVP.Moments.Tree

variable {n : ℕ}

/-- Only a finite-law wrapper around the existing T05 uniform PMF. -/
def uniformLaw (C : Type*) [Fintype C] [Nonempty C] : FiniteLaw C :=
  FiniteLaw.ofFintype (Grid.uniformPMF C)

theorem uniformLaw_prod_pmf (C : Type*) [Fintype C] [Nonempty C] :
    ((uniformLaw C).prod (uniformLaw C)).pmf = Grid.uniformPMF (C × C) := by
  ext ca
  rw [FiniteLaw.prod_pmf_apply]
  simp [uniformLaw, FiniteLaw.ofFintype, Grid.uniformPMF_apply, Fintype.card_prod,
    ENNReal.mul_inv]

namespace Data

end Data

end LinftySVP.Moments.Tree
