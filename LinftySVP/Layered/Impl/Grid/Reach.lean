import LinftySVP.Layered.Impl.Grid.Gram
import LinftySVP.Layered.Impl.Grid.Mesh

/-! Recover the actual reduction and output widths for either wire mode. Any
successful draw from an active grid is a possible root offset at its own
scale, including when the accepted modulus is composite. -/

namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Model

theorem active_data {r : Reduction} {a : Input} {d : GridData a.n} (active : activeGrid r a d) :
    ∃ ell ∈ scaleGrid a.B a.valid.1, ∃ g, ReducedAt r a ell g ∧ d = rootData a.B g ell := by
  obtain ⟨ell,he,z,g,hg,hr⟩ := active
  exact ⟨ell,he,g,hg,(root_return hr).1⟩

theorem modulus_ge_two {r : Reduction} {a : Input} {g : Model.Gamma a.n} {ell : ℚ}
    (hg : ReducedAt r a ell g) : 2 ≤ g.p := by
  obtain ⟨g₀,⟨p,hp,gen⟩,h⟩ := hg
  obtain ⟨A,_,rfl,_⟩ := reduced_return h
  change 2 ≤ g₀.p
  rw [gamma_prime_tag gen]
  exact (primeSearchLower_ge_two a.B ell).trans (primeLoop_range _ _ _ _ _ p hp).1

end LinftySVP.Layered.Main.Impl.Grid
