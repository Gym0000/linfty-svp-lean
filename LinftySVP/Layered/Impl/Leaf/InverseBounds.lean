import LinftySVP.Layered.Impl.Leaf.InversePass

/-! Original leaf word bounds for denominator clearing, Bird iteration,
cofactors and the normalized inverse entries. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InverseBounds

open Algorithm Model ReduceBasis Prime.Prepare
open Prime.Prepare.Bird (magnitude)
open private words_basis from LinftySVP.Layered.Impl.Leaf.InverseSource
open private read_matrix from LinftySVP.Layered.Impl.Leaf.InverseEntry

def entryBits (a : Input) := payloadBits a + (1+a.n*(1+a.n*payloadBits a))
def determinantBits (a : Input) := a.n*a.n+a.n*entryBits a+1

private theorem raw_words {a : Input} {d : GridData a.n} {c : Vec a.n}
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    ∀ i j, Rational.Width (d.gamma.basis i j) (payloadBits a) := by
  intro i j
  apply words_basis word
  simp [entries,List.mem_flatten,List.mem_ofFn]
  exact ⟨i,j,rfl⟩

private theorem cleared {a : Input} {d : GridData a.n} {c : Vec a.n}
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    ∀ i j, bits (integers d.gamma.basis i j) ≤ entryBits a :=
  Inverse.cleared_width _ (raw_words word)

private theorem replaced {a : Input} {d : GridData a.n} {c : Vec a.n}
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    ∀ i j r t, bits (Inverse.replaced d.gamma.basis i j r t) ≤ entryBits a := by
  intro i j r t
  unfold Inverse.replaced
  by_cases h : r=j
  · subst r
    rw [Matrix.updateRow_self]
    simp only [Pi.single_apply]
    have w : 1 ≤ entryBits a := by unfold entryBits; omega
    split
    · exact w
    · exact Nat.zero_le _
  · rw [Matrix.updateRow_ne h]
    exact cleared word r t

private theorem envelope_le (n E X : ℕ) (nX : n+1 ≤ X) (entry : E ≤ 4*X^3) (Xpos : 1 ≤ X) :
    addressBits (SignedDet.envelope n (2^E)) ≤ 12*X^4+1 := by
  let U := (2 : ℕ)^E
  have powWidth : addressBits U ≤ E*2+1 := by
    simpa only [show addressBits 2 = 2 by decide] using Implementation.addressBits_pow_le 2 E
  have nn : addressBits (n+1) ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have widthLeft : addressBits (2*(n+1)) ≤ 2+X := by
    apply (Implementation.addressBits_mul_le 2 (n+1)).trans
    exact Nat.add_le_add_left (nn.trans nX) 2
  have amount (b z : ℕ) (h : b ≤ z) (hz : 1 ≤ z) : (2+b)+(8*z+1) ≤ 12*z := by omega
  have growBits : addressBits (SignedDet.growth n U) ≤ 12*X^3 := by
    unfold SignedDet.growth
    exact ((Implementation.addressBits_mul_le (2*(n+1)) U).trans
      (Nat.add_le_add widthLeft (powWidth.trans (by omega)))).trans
      (amount X (X^3) (Nat.le_self_pow (by decide) _) (Nat.one_le_pow _ _ Xpos))
  exact (Implementation.addressBits_pow_le (SignedDet.growth n U) (n+1)).trans
    ((Nat.add_le_add_right (Nat.mul_le_mul nX growBits) 1).trans_eq (by ring))

private theorem cubic_add (x T : ℕ) (h : x ≤ T) (one : 1 ≤ T) :
    x+(1+(x+T)) ≤ 4*T := by omega

private theorem quadratic_add (x T : ℕ) (h : x ≤ T) (one : 1 ≤ T) :
    x+4*T+1 ≤ 6*T := by omega

private theorem linear_budget (x M : ℕ) (h : x ≤ M) (one : 1 ≤ M) :
    (2*(6*x)+1 ≤ 100*M) ∧ (12*x+1 ≤ 100*M) := by omega

private theorem grow_numbers (n P X W : ℕ) (nX : n+1 ≤ X) (PX : P ≤ X) (env : 100*X^6 ≤ W) :
    let E := P+(1+n*(1+n*P))
    2*(n*n+n*E+1)+1 ≤ W ∧ addressBits (SignedDet.envelope n (2^E)) ≤ W := by
  let E := P+(1+n*(1+n*P))
  have X1 : 1 ≤ X := (Nat.succ_pos n).trans_le nX
  have small : n ≤ X := (Nat.le_succ n).trans nX
  have n2 : n*n ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul small small
  have nP : n*P ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul small PX
  have t := Nat.mul_le_mul small (Nat.add_le_add_left nP 1)
  have termEq : X*(1+X^2) = X+X^3 := by ring
  rw [termEq] at t
  have hiE : E ≤ 4*X^3 :=
    (Nat.add_le_add PX (Nat.add_le_add_left t 1)).trans
      (cubic_add X (X^3) (Nat.le_self_pow (by decide) _) (Nat.one_le_pow _ _ X1))
  have x2 : X^2 ≤ X^4 := Nat.pow_le_pow_right X1 (by decide)
  have mulE := Nat.mul_le_mul small hiE
  have scale : X*(4*X^3) = 4*X^4 := by ring
  rw [scale] at mulE
  have db : n*n+n*E+1 ≤ 6*X^4 :=
    (Nat.add_le_add_right (Nat.add_le_add n2 mulE) 1).trans (quadratic_add _ _ x2 (Nat.one_le_pow _ _ X1))
  have budget := linear_budget (X^4) (X^6) (Nat.pow_le_pow_right X1 (by decide)) (Nat.one_le_pow _ _ X1)
  have safe : addressBits (SignedDet.envelope n (2^E)) ≤ 100*X^6 :=
    (envelope_le n E X nX hiE X1).trans budget.2
  exact ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left 2 db) 1).trans (budget.1.trans env),safe.trans env⟩

private theorem grow {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    2*determinantBits a+1 ≤ (w.env 0).width ∧
      bits (SignedDet.envelope a.n (2^entryBits a) : ℤ) ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have nX : a.n+1 ≤ X :=
    (Nat.add_le_add (Nat.le_add_right a.n a.S |> (·.trans (Nat.le_add_right _ (payloadBits a))))
      (by decide : 1 ≤ 2))
  have PX : payloadBits a ≤ X :=
    (Nat.le_add_left (payloadBits a) (a.n+a.S)).trans (Nat.le_add_right _ _)
  have wh : w.width ≤ (w.env 0).width :=
    (Nat.le_add_right w.width (addressBits (max w.hi 0))).trans (Nat.le_add_right _ 2)
  rw [Implementation.bits_natCast]
  exact grow_numbers a.n (payloadBits a) X _ nX PX (fit.trans wh)

theorem ready {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (word : (Request.leaf d c : Request a .leaf).widthOK) (fit : stdWidth a ≤ w.width) :
    InversePass.WordBudget w d.gamma.basis (2^entryBits a) (determinantBits a) ∧
      magnitude a.n (BirdDet.get a.n (InverseCopy.table d.gamma.basis)) (2^entryBits a) := by
  let A := d.gamma.basis
  have hw := (grow fit)
  have hd : bits (denominator A : ℤ) ≤ 1+a.n*(1+a.n*payloadBits a) :=
    Inverse.denominator_width A (raw_words word)
  have ep : 1+a.n*(1+a.n*payloadBits a) ≤ entryBits a := by unfold entryBits; omega
  have ed : entryBits a ≤ determinantBits a := by
    unfold determinantBits
    have w := Nat.le_mul_of_pos_left (entryBits a) a.valid.1
    omega
  have fitE : entryBits a ≤ (w.env 0).width := ed.trans (by have := hw.1; omega)
  have pos : 0 < 2^entryBits a := pow_pos (by decide) _
  have words' (q : ℚ) (hq : q ∈ entries A) :
      bits q.num ≤ (w.env 0).width ∧ bits (q.den : ℤ) ≤ (w.env 0).width ∧
        bits (scaled (denominator A) q) ≤ (w.env 0).width := by
    have qW := words_basis word q hq
    have le : payloadBits a ≤ entryBits a := by unfold entryBits; omega
    have scaled : bits (scaled (denominator A) q) ≤ entryBits a := by
      unfold scaled entryBits
      rw [Int.natCast_ediv]
      exact (Random.bits_mul_le _ _).trans (Nat.add_le_add qW.num
        ((Implementation.bits_ediv_le _ _).trans hd))
    exact ⟨qW.num.trans (le.trans fitE),qW.den.trans (le.trans fitE),scaled.trans fitE⟩
  have repl i j : magnitude a.n (BirdDet.get a.n (InverseEntry.flat (Inverse.replaced A i j))) (2^entryBits a) := by
    intro r hr t ht
    rw [read_matrix (InverseEntry.flat_size _) ⟨r,hr⟩ ⟨t,ht⟩,InverseEntry.flat_matrix]
    exact (Nat.size_le.mp (replaced word i j ⟨r,hr⟩ ⟨t,ht⟩)).le
  refine ⟨⟨pos,words',repl,hw.2,hd.trans (ep.trans ed),
    Inverse.determinant_width _ (cleared word),fun i j => Inverse.determinant_width _ (replaced word i j),hw.1⟩,?_⟩
  intro i hi j hj
  rw [read_matrix (InverseCopy.table_length A) ⟨i,hi⟩ ⟨j,hj⟩,InverseCopy.matrix]
  exact (Nat.size_le.mp (cleared word ⟨i,hi⟩ ⟨j,hj⟩)).le

end LinftySVP.Layered.Main.Impl.Leaf.InverseBounds
