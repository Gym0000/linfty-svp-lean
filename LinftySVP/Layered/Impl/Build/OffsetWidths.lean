import LinftySVP.Layered.Impl.Grid.Sharp
import LinftySVP.Layered.Impl.Build.Denominators
import LinftySVP.Layered.Proofs.NodeWords

/-! Use the actual mesh denominator, column radius and common lattice of a
reachable node to pay for Euclidean normalization with the node's glue fee. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Model Superlattice FasterSVP.GDD26 Preprocessing
open private node_ctx meshDen meshDen_pos' meshDen_bits cell_abs
  from LinftySVP.Layered.Proofs.NodeWords
open private Grid.Sharp.sizes from LinftySVP.Layered.Impl.Grid.Sharp
open private rat_words from LinftySVP.Layered.Main.Interface

theorem sharp_offset {r : Reduction} {a : Input} {d : GridData a.n} {k c}
    (spec : ReductionSpec r) (node : NodeAt r a d k c) (i : Fin a.n) :
    RightCore.smallPair (c i) (Grid.Sharp.width a) := by
  obtain ⟨ell,g,A,md,w,he,hg,_,hs,hv,hp,pass,hmd,rep,_,divides⟩ := node_ctx r a node
  have same : SameLattice A g.basis := hs ▸ (spec _ hv).1
  obtain ⟨D,dp,db,dv⟩ := C5.reachable_denominator a ell he g hg
  have dm : md.size ≤ meshBits a := by
    obtain ⟨p,prime,gen⟩ := hg
    rw [← gamma_prime_tag gen] at prime
    rw [hmd]; exact meshDen_bits a g.p ell he prime hp
  have den : (denLcm A).size ≤ a.S+primeBits a+1 := by
    rw [Preprocessing.denLcm_eq_of_sameLattice same]
    exact (Nat.size_le_size (Nat.le_of_dvd dp dv)).trans db
  have pos := Nat.mul_pos (hmd ▸ meshDen_pos' a g.p ell hp) (denLcm_pos A)
  have enc := encRat_length_le_of_abs_le_pow (c i) (md*denLcm A) _ pos (divides i)
    (cell_abs a A ell he pass (A4Math.det_ne_zero_of_sameLattice same hv.2) w c rep i)
  change (encRat (c i)).length ≤ 2*(candidateEncodingBound a.B+12*a.n+18)+4*(md*denLcm A).size+3 at enc
  have size := Encoding.natSize_mul_le md (denLcm A)
  obtain ⟨cb,p,m⟩ := Grid.Sharp.sizes a
  have n : a.n ≤ a.X := by unfold Input.X; omega
  have s : a.S ≤ a.X := by unfold Input.X; omega
  have t := Nat.pow_le_pow_right a.positive (by decide : 10 ≤ 94)
  have l := Nat.le_self_pow (by decide : 94≠0) a.X
  have o := Nat.one_le_pow 94 a.X a.positive
  have bound : (encRat (c i)).length ≤ Grid.Sharp.width a := by
    unfold Grid.Sharp.width
    norm_num1 at cb p m ⊢
    omega
  exact ⟨(Nat.size_le.mp ((rat_words _ (by simp [wordsQ] : (c i).num ∈ _)).trans bound)).le,
    (Nat.size_le.mp ((rat_words _ (by simp [wordsQ] : ((c i).den:ℤ) ∈ _)).trans bound)).le⟩

theorem sharp_matrix {x : Ctx} {σ : Node x.a.n} (spec : ReductionSpec x.r) (good : σ.Good x)
    (i j : Fin x.a.n) : RightCore.smallPair (x.basis i j) (Grid.Sharp.width x.a) :=
  let b := Grid.Sharp.shift spec good.node.active
  ⟨b.num i j,b.den i j⟩

end LinftySVP.Layered.Main.Impl.Build
