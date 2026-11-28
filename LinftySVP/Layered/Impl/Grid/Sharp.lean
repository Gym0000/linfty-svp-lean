import LinftySVP.Layered.Impl.Grid.Domain
import LinftySVP.Layered.Impl.Grid.Initial
import LinftySVP.Layered.Proofs.C5.Words

/-! Reachable basis and mesh widths are substantially smaller than the
interface's general-purpose packet width. This estimate pays for the
Euclidean normalizations at the end of a successful draw. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Sharp
open Algorithm Model FasterSVP.GDD26 Preprocessing
open private rat_words from LinftySVP.Layered.Main.Interface

def width (a : Input) := 10^30*a.X^94

private theorem sizes (a : Input) :
    candidateEncodingBound a.B ≤ 1200*a.X^10 ∧ primeBits a ≤ 10^25*a.X^94 ∧
      meshBits a ≤ 10^27*a.X^94 := by
  let X := a.X
  have x0 := a.positive
  have s0 := Initial.size_pos a
  have dn : a.n+2 ≤ X := by unfold X Input.X; omega
  have n : a.n ≤ X := by omega
  have S : a.S ≤ X := by unfold X Input.X; omega
  have up (i j : ℕ) (ij : i ≤ j) : X^i ≤ X^j := Nat.pow_le_pow_right x0 ij
  have one (i : ℕ) : 1 ≤ X^i := Nat.one_le_pow i X x0
  have linear (j : ℕ) (hj : j≠0) : X ≤ X^j := Nat.le_self_pow hj X
  have cb : candidateEncodingBound a.B ≤ 2*X+312*X^4+14+54*X^7*(4*X^3+12) := by
    change 2*a.n+312*a.S^4+14+54*X^7*(4*a.n^3+12) ≤ _
    gcongr
  have cb' : candidateEncodingBound a.B ≤ 1200*X^10 := by
    ring_nf at cb
    have := linear 10 (by decide); have := up 4 10 (by decide); have := up 7 10 (by decide)
    have := one 10
    omega
  have det : determinantEncodingBound a.B ≤ 2*(X*X+X*X)+4*(X*(X+1)+1)+3 := by
    change 2*(a.n*a.n+a.n*a.S)+4*(a.n*(a.S+1)+1)+3 ≤ _
    gcongr
  have hh : hMajor a.n ≤ (8*32^14)*X^94 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dn 94)
  have term := Nat.mul_le_mul n cb'
  have p : primeBits a ≤ 10^25*X^94 := by
    have := linear 94 (by decide); have := up 2 94 (by decide); have := up 11 94 (by decide)
    have := one 94
    unfold primeBits
    ring_nf at term hh det
    norm_num1
    omega
  have dep : depthSearchBound a.n ≤ 304*X^6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : a.n+1 ≤ X) _)
  have term2 : (depthSearchBound a.n+1)*(4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B)
      ≤ (304*X^6+1)*(4*X^3+19+23*(304*X^6)+1200*X^10) := by gcongr
  refine ⟨cb',p,?_⟩
  have := linear 94 (by decide); have := one 94
  have := up 3 94 (by decide); have := up 6 94 (by decide); have := up 9 94 (by decide)
  have := up 10 94 (by decide); have := up 12 94 (by decide); have := up 16 94 (by decide)
  calc
    meshBits a ≤ 2*(10^25*X^94 + X + 1200*X^10 +
        (304*X^6+1)*(4*X^3+19+23*(304*X^6)+1200*X^10) + 10*X)+17 := by
      unfold meshBits; gcongr
    _ ≤ 10^27*a.X^94 := by change _ ≤ 10^27*X^94; ring_nf; omega

theorem fits_payload (a : Input) : width a ≤ payloadBits a := by
  let X := a.X
  have p : 2 ≤ X := by unfold X Input.X; have := a.valid.1; omega
  have t : 10^10 ≤ X^162 := (by decide : 10^10 ≤ 2^34).trans
    ((Nat.pow_le_pow_left p _).trans (Nat.pow_le_pow_right (by omega : 0<X) (by decide)))
  have eq : 10^30*X^94 ≤ 10^20*X^256 := by
    calc
      _ = 10^20*(X^94*10^10) := by rw [Nat.mul_comm (X^94),← Nat.mul_assoc]; rfl
      _ ≤ 10^20*(X^94*X^162) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t)
      _ = _ := by rw [← pow_add]
  have step := Nat.mul_le_mul_left (10^20) (Nat.pow_le_pow_left (show X ≤ a.n+a.S+2 by unfold X Input.X; omega) 256)
  exact (eq.trans step).trans (by unfold payloadBits; omega)

private theorem matrix_encoding {r : Reduction} (spec : ReductionSpec r) {a : Input} {ell : ℚ}
    {g : Model.Gamma a.n} (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) (i j : Fin a.n) :
    (encRat (g.basis i j)).length ≤ width a := by
  obtain ⟨before,reachable,next⟩ := hg
  obtain ⟨A,ret,rfl,pass⟩ := reduced_return next
  change (encRat (A i j)).length ≤ _
  have hv : ValidInput before.basis := by
    by_contra h; simp [reduced,h,costed_value] at ret
  have eq : A=r.select before.basis := by
    simpa only [reduced,ite_eq_left hv,costed_value,PMF.mem_support_pure_iff,Option.some.injEq] using ret
  have same : SameLattice A before.basis := eq ▸ (spec _ hv).1
  obtain ⟨D,dp,db,dv⟩ := C5.reachable_denominator a ell he before reachable
  have den := entry_den_dvd_of_mem_lattice before.basis (same ▸ A4Math.col_mem_lattice A j) i
  have bits := encRat_length_le_of_abs_le_pow _ D _ dp (den.trans dv) (C5.radius_magnitude a ell he A pass i j)
  change (encRat (A i j)).length ≤ 2*(candidateEncodingBound a.B+10*(a.n+1)+8)+4*D.size+3 at bits
  obtain ⟨cb,p,_⟩ := sizes a
  have n : a.n ≤ a.X := by unfold Input.X; omega
  have s : a.S ≤ a.X := by unfold Input.X; omega
  have t := Nat.pow_le_pow_right a.positive (by decide : 10 ≤ 94)
  have l := Nat.le_self_pow (by decide : 94≠0) a.X
  have o := Nat.one_le_pow 94 a.X a.positive
  unfold width; norm_num1 at p ⊢; omega

private theorem mesh_encoding {r : Reduction} {a : Input} {ell : ℚ} {g : Model.Gamma a.n}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) :
    (encRat (mesh a.B g.p ell)).length ≤ width a := by
  obtain ⟨before,⟨p,hp,gen⟩,next⟩ := hg
  obtain ⟨A,_,rfl,_⟩ := reduced_return next
  change (encRat (mesh a.B before.p ell)).length ≤ _
  rw [gamma_prime_tag gen]
  have positive := (primeSearchLower_ge_two a.B ell).trans (primeLoop_range _ _ _ _ _ p hp).1
  have m := Implementation.scheduledMesh_candidate_encoding a.B p a.valid.1 (by omega) ell he
  have pb := prime_bits a he hp
  have compare : Implementation.scheduledMeshEncodingBound a.B p ≤ meshBits a := by
    unfold Implementation.scheduledMeshEncodingBound meshBits
    change 2*(p.size+a.S+_+_+_)+17 ≤ _
    omega
  refine (m.trans compare).trans ((sizes a).2.2.trans ?_)
  unfold width
  apply Nat.mul_le_mul_right
  decide

theorem root {r : Reduction} (spec : ReductionSpec r) {a : Input} {ell : ℚ} {g : Model.Gamma a.n}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) :
    Bounds.Inputs (rootData a.B g ell) (width a) := by
  let d := rootData a.B g ell
  have mat (i j : Fin a.n) := matrix_encoding spec he hg i j
  have mesh : (encRat d.delta).length ≤ width a := mesh_encoding he hg
  refine ⟨fun i j => ?_,fun i j => ?_,?_,?_⟩
  · exact (Nat.size_le.mp ((rat_words _ (by simp [wordsQ] : (g.basis i j).num ∈ _)).trans (mat i j))).le
  · exact (Nat.size_le.mp ((rat_words _ (by simp [wordsQ] : ((g.basis i j).den:ℤ) ∈ _)).trans (mat i j))).le
  · exact (Nat.size_le.mp ((rat_words _ (by simp [wordsQ] : d.delta.num ∈ _)).trans mesh)).le
  · exact (Nat.size_le.mp ((rat_words _ (by simp [wordsQ] : (d.delta.den:ℤ) ∈ _)).trans mesh)).le

theorem shift {r : Reduction} (spec : ReductionSpec r) {a : Input} {d : GridData a.n} (active : activeGrid r a d) :
    Bounds.Inputs d (width a) := by
  obtain ⟨ell,he,g,hg,rfl⟩ := active_data active
  exact root spec he hg

end LinftySVP.Layered.Main.Impl.Grid.Sharp
