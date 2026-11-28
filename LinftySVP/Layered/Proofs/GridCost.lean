import LinftySVP.Layered.Proofs.PhaseCostBasic

/-! The period sampler's bit length follows from the encoded reduced basis and mesh. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model PhaseCosts FasterSVP.GDD26 Preprocessing.ClosureB07Polynomial
open scoped BigOperators

namespace PhaseCosts

theorem den_le_of_encoding {q : ℚ} {B : ℕ} (h : (encRat q).length ≤ B) :
    q.den ≤ 2^B := by
  rw [Preprocessing.Encoding.encRat_length] at h
  exact (Nat.size_le.mp (show q.den.size ≤ B by omega)).le

private def basisLengthBound (a : Input) : ℕ :=
  2*(2*a.n+1)+a.n*a.n*(4*payloadBits a+3)

private theorem basis_length_poly : Poly Input.X basisLengthBound := by
  let c := fun k => Poly.constant (X := Input.X) k
  have header := ((c 2).mul dim_poly).add Input.positive (c 1)
  have entry := ((c 4).mul payload_poly).add Input.positive (c 3)
  exact ((c 2).mul header).add Input.positive ((dim_poly.mul dim_poly).mul entry)

private theorem basis_length_le (a : Input) (g : Gamma a.n)
    (words : WordBound a (gammaWords g)) : size g.basis ≤ basisLengthBound a := by
  have mem (i j : Fin a.n) {z : ℤ} (h : z ∈ wordsQ (g.basis i j)) : z ∈ gammaWords g := by
    refine List.mem_cons.mpr (Or.inr (List.mem_append_right _ (List.mem_cons.mpr (Or.inr ?_))))
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩,
      List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩⟩
  have each (i j : Fin a.n) : (encRat (g.basis i j)).length ≤ 4*payloadBits a+3 := by
    have num := words _ (mem i j (by simp [wordsQ] : (g.basis i j).num ∈ _))
    have den := words _ (mem i j (by simp [wordsQ] : ((g.basis i j).den : ℤ) ∈ _))
    change (g.basis i j).num.natAbs.size ≤ _ at num
    change (g.basis i j).den.size ≤ _ at den
    rw [Preprocessing.Encoding.encRat_length]
    omega
  have total : (∑ i : Fin a.n, ∑ j : Fin a.n, (encRat (g.basis i j)).length) ≤
      a.n*a.n*(4*payloadBits a+3) := by
    calc
      _ ≤ ∑ _i : Fin a.n, ∑ _j : Fin a.n, (4*payloadBits a+3) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
      _ = _ := by simp [Nat.mul_assoc]
  rw [Preprocessing.Encoding.size_eq_sum]
  have header := Preprocessing.Encoding.encNat_length_le_value a.n
  unfold basisLengthBound
  omega

theorem reduced_mesh_encoding {r : Reduction} {a : Input} {ell : ℚ} {g : Gamma a.n}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) :
    (encRat (mesh a.B g.p ell)).length ≤ payloadBits a := by
  obtain ⟨g₀,⟨p,hp,hgen⟩,hred⟩ := hg
  obtain ⟨A,_,rfl,_⟩ := reduced_return hred
  change (encRat (mesh a.B g₀.p ell)).length ≤ _
  rw [gamma_prime_tag hgen]
  exact mesh_bits a he hp

private theorem common_den_le (qs : List ℚ) (b : ℕ)
    (h : ∀ q ∈ qs, q.den ≤ 2^b) : commonDen qs ≤ 2^(b*qs.length) := by
  have aux (s : ℕ) : qs.foldl (fun acc q => Nat.lcm acc q.den) s ≤ s*2^(b*qs.length) := by
    induction qs generalizing s with
    | nil => simp
    | cons q qs ih =>
      rw [List.foldl_cons, List.length_cons, Nat.mul_succ, pow_add]
      calc
        _ ≤ (s.lcm q.den)*2^(b*qs.length) := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _
        _ ≤ (s*2^b)*2^(b*qs.length) := by
          apply Nat.mul_le_mul_right
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left s (h q (by simp)))
        _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm (2^b)]
  simpa only [commonDen, Nat.one_mul] using aux 1

private def periodEntryBound (a : Input) : ℕ :=
  52*(basisLengthBound a)^4 + payloadBits a

def shiftBits (a : Input) : ℕ := periodEntryBound a*(a.n*a.n)*a.n

theorem shift_bits_poly : Poly Input.X shiftBits := by
  have entry := ((Poly.constant 52).mul (basis_length_poly.pow 4)).add Input.positive payload_poly
  exact (entry.mul (dim_poly.mul dim_poly)).mul dim_poly

private theorem period_le (a : Input) (d : GridData a.n)
    (words : WordBound a (gammaWords d.gamma))
    (hδ : (encRat d.delta).length ≤ payloadBits a) :
    period d ≤ 2^(periodEntryBound a*(a.n*a.n)) := by
  let A := rationalInverse d.gamma.basis
  let qs := (entries A).map (· * d.delta)
  have hsize : size A ≤ 52*(basisLengthBound a)^4 :=
    (inverse_size_polynomial _ a.valid.1).trans
      (Nat.mul_le_mul_left 52 (Nat.pow_le_pow_left (basis_length_le a _ words) 4))
  have len : qs.length = a.n*a.n := by
    simp [qs, entries, List.length_flatten, List.map_ofFn, Function.comp_def]
  have hden : ∀ q ∈ qs, q.den ≤ 2^(periodEntryBound a) := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    obtain ⟨row,hrow,htr⟩ := List.mem_flatten.mp ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp htr
    apply den_le_of_encoding
    exact (Preprocessing.Encoding.encRat_mul_length_le _ _).trans
      (Nat.add_le_add ((Preprocessing.matrix_entry_encoding_length_le A i j).trans hsize) hδ)
  exact (common_den_le qs (periodEntryBound a) hden).trans_eq (by rw [len])

theorem shift_ops (a : Input) (d : GridData a.n)
    (words : WordBound a (gammaWords d.gamma)) (hδ : (encRat d.delta).length ≤ payloadBits a) :
    (shift a.S d).OpsLe (drawCost (attempts a.n a.S) (shiftBits a)+overhead a.n a.S) :=
  andThen_ops (uniform_ops (pow_le_two_pow_mul (period_le a d words hδ) a.n))
    (fun _ _ => costed_ops _ _)

end PhaseCosts

theorem gridCost_holds : ForReductions fun r => ReducedWordsBound r → PhaseCost r .grid := by
  intro r _ widths
  have all := ((draw_poly shift_bits_poly).add Input.positive fee_poly).add Input.positive fee_poly
  obtain ⟨C,k,h⟩ := Exp.ofPoly (n := Input.n) all
  refine ⟨C,k,?_⟩
  intro a ell he job kind reached
  cases job <;> try cases kind
  rename_i v g
  obtain ⟨eqn,hg⟩ := reached
  subst v
  let d : GridData a.n := ⟨g,ell,mesh a.B g.p ell⟩
  have hs := shift_ops a d (widths a ell he g hg) (reduced_mesh_encoding he hg)
  change (root a.B g ell).OpsLe _
  exact ops_mono (andThen_ops hs (fun _ _ => costed_ops _ _)) (h a)

end LinftySVP.Layered.Main
