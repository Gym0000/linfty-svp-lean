import LinftySVP.Layered.Impl.Grid.Bounds
import LinftySVP.Layered.Impl.Grid.Reach

namespace LinftySVP.Layered.Main.Impl.Grid.Domain
open Algorithm Model
open private rat_words from LinftySVP.Layered.Main.Interface

theorem entryWord {n} (g : Model.Gamma n) (i j : Fin n) (z : ℤ) (hz : z ∈ wordsQ (g.basis i j)) :
    z ∈ gammaWords g := by
  refine List.mem_cons.mpr (Or.inr (List.mem_append_right _ (List.mem_cons.mpr (Or.inr ?_))))
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩⟩

private theorem inputs {a : Input} (d : GridData a.n) (g : WordBound a (gammaWords d.gamma))
    (meshWord : WordBound a (wordsQ d.delta)) : Bounds.Inputs d (payloadBits a) := by
  refine ⟨fun i j => ?_,fun i j => ?_,?_,?_⟩
  · exact (Nat.size_le.mp (g _ (entryWord d.gamma i j _ (by simp [wordsQ] : (d.gamma.basis i j).num ∈ _)))).le
  · exact (Nat.size_le.mp (g _ (entryWord d.gamma i j _ (by simp [wordsQ] : ((d.gamma.basis i j).den:ℤ) ∈ _)))).le
  · exact (Nat.size_le.mp (meshWord _ (by simp [wordsQ] : d.delta.num ∈ _))).le
  · exact (Nat.size_le.mp (meshWord _ (by simp [wordsQ] : (d.delta.den:ℤ) ∈ _))).le

theorem mesh_words {r : Reduction} {a : Input} {g : Model.Gamma a.n} {ell : ℚ}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) :
    WordBound a (wordsQ (mesh a.B g.p ell)) := by
  obtain ⟨before,⟨p,hp,gen⟩,next⟩ := hg
  obtain ⟨A,_,rfl,_⟩ := reduced_return next
  change WordBound a (wordsQ (mesh a.B before.p ell))
  rw [gamma_prime_tag gen]
  exact fun z hz => (rat_words _ hz).trans (mesh_bits a he hp)

theorem root_mesh_size {r : Reduction} {a : Input} {g : Model.Gamma a.n} {ell : ℚ}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) :
    (Mesh.denominator a.B g.p ell).size ≤ payloadBits a := by
  have hp := modulus_ge_two hg
  have form := Mesh.packet a.B g.p ell a.valid.1 (by omega) (scaleGrid_positive a.B a.valid.1 a.valid.2 he)
  apply (mesh_words he hg) ((Mesh.denominator a.B g.p ell : ℕ):ℤ)
  rw [form]; simp

end LinftySVP.Layered.Main.Impl.Grid.Domain
