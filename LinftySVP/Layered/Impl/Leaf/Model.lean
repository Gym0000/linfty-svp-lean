import LinftySVP.Layered.Impl.Kit
import LinftySVP.Layered.Proofs.LeafProposalBound

/-! The mutable leaf list stores occurrences in chronological order. These
laws connect that order and an early-exit countdown to the frozen model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Model
open scoped Classical

def radius {n : ℕ} (d : GridData n) := rationalWidth n d.ell (treeDepth n)

def halfSide {n : ℕ} (d : GridData n) : ℤ := ⌈(radius d+fmax n d.ell)/d.delta⌉

def proposalModulus {n : ℕ} (d : GridData n) : ℕ := (2*halfSide d).toNat^n

def offset {n : ℕ} (d : GridData n) (rank : ℕ) : Vec n :=
  fun i => d.delta * ((digit (2*halfSide d).toNat rank i.val : ℤ)-halfSide d)

def point {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) : Vec n :=
  offset d rank - reduceCoset d.gamma.basis (offset d rank-c)

def retention {n : ℕ} (d : GridData n) : ℚ := proposals d / (⌈proposals d⌉₊ : ℕ)

theorem point_eq {n : ℕ} (d : GridData n) (c : Vec n) (rank : ℕ) :
    point d c rank =
      c + d.gamma.basis.mulVec (fun i => (⌊(rationalInverse d.gamma.basis).mulVec
        (offset d rank-c) i⌋ : ℤ)) := by
  unfold point reduceCoset
  abel

/-- Positivity for the executable draw does not require that the prime test
was correct. The active grid supplies a positive modulus even on a
false-positive path of the finite experiment. -/
theorem mesh_positive {r a d k c} (h : NodeAt r a d k c) :
    0 < d.ell ∧ 0 < d.delta := by
  obtain ⟨ell, he, z, g, hg, hout⟩ := h.active
  obtain ⟨raw, ⟨p, hp, hgamma⟩, hred⟩ := hg
  have hp0 := primeSearchLower_ge_two a.B ell
  have hp1 := (primeLoop_range _ _ _ _ _ _ hp).1
  obtain ⟨A, _, hA, _⟩ := reduced_return hred
  rw [(root_return hout).1]
  refine ⟨scaleGrid_positive a.B a.valid.1 a.valid.2 he, ?_⟩
  change 0 < Implementation.scheduledMesh a.B g.p ell
  rw [hA]
  change 0 < Implementation.scheduledMesh a.B raw.p ell
  rw [gamma_prime_tag hgamma]
  exact Implementation.scheduledMesh_pos _ _ _ a.valid.1 (by omega)

theorem proposalModulus_positive {r a d k c} (h : NodeAt r a d k c) :
    0 < proposalModulus d := by
  obtain ⟨he, hd⟩ := mesh_positive h
  have hR : 0 < radius d := LeafProposalBound.leaf_width_pos he _
  have hF : 0 ≤ fmax a.n d.ell := by rw [fmax_default]; positivity
  have hb : 0 < halfSide d := by
    change 0 < ⌈(radius d+fmax a.n d.ell)/d.delta⌉
    exact Int.lt_ceil.mpr (by push_cast; exact div_pos (by linarith) hd)
  unfold proposalModulus
  exact pow_pos (by omega) _

theorem proposal_count {r a d k c} (node : NodeAt r a d k c) :
    0 < ⌈proposals d⌉₊ ∧ ⌈proposals d⌉₊ ≤ 3*N a.n := by
  have he := (mesh_positive node).1
  have hR : 0 < radius d := LeafProposalBound.leaf_width_pos he _
  have hF : 0 ≤ fmax a.n d.ell := by rw [fmax_default]; positivity
  have ratio : 0 < (radius d+fmax a.n d.ell)/radius d := div_pos (by linarith) hR
  refine ⟨Nat.ceil_pos.mpr ?_, LeafProposalBound.proposals_le d a.valid.1 he⟩
  exact mul_pos (by exact_mod_cast N_pos a.n) (pow_pos ratio _)

private theorem andThen_assoc {α β γ : Type} (u : Comp (Answer α))
    (f : α → Comp (Answer β)) (g : β → Comp (Answer γ)) :
    andThen (andThen u f) g = andThen u (fun x => andThen (f x) g) := by
  unfold andThen
  rw [Comp.bind_assoc]
  congr 1
  funext a
  cases a <;> simp

private theorem map_andThen {α β γ : Type} (u : Comp (Answer α))
    (f : α → Comp (Answer β)) (g : β → γ) :
    mapC (fun v => v.map g) (andThen u f) =
      andThen u (fun x => mapC (fun v => v.map g) (f x)) := by
  unfold mapC andThen
  rw [Comp.bind_assoc]
  congr 1
  funext a
  cases a <;> simp [Except.map]

private theorem map_pay {α β : Type} (f : α → β) (cost : ℕ) (c : Comp α) :
    mapC f (Comp.pay cost c) = Comp.pay cost (mapC f c) :=
  Comp.bind_assoc _ _ _

/-- Appending one kept occurrence to the stored list has the same guard
and failure as consing onto the frozen reverse accumulator. -/
def appendStep {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (xs : List (Vec n)) :
    Comp (Answer (List (Vec n))) :=
  andThen (uniform (proposalModulus d) (attempts n S)) fun rank =>
    let y := point d c rank
    Comp.pay (overhead n S) <| if y ∈ cube (radius d) then
      andThen (bernoulli (retention d) (attempts n S)) fun keep =>
        costed (overhead n S) (if keep then
          (guardList xs.length (Lcap n)).map (fun _ => xs ++ [y])
        else .ok xs)
    else Comp.pure (.ok xs)

theorem appendStep_reverse {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (xs : List (Vec n)) :
    mapC (fun v => v.map List.reverse) (leafStep S d c xs) = appendStep S d c xs.reverse := by
  unfold leafStep appendStep
  change mapC _ (andThen (uniform (proposalModulus d) (attempts n S)) _) = _
  rw [map_andThen]
  congr 1
  funext rank
  let y := point d c rank
  change mapC _ (Comp.pay _ (if y ∈ cube (radius d) then _ else _)) = _
  rw [map_pay]
  congr 1
  by_cases inCube : y ∈ cube (radius d)
  · rw [ite_eq_left inCube, ite_eq_left inCube, map_andThen]
    congr 1
    funext keep
    cases keep with
    | false => simp [costed, mapC, Except.map]
    | true =>
      by_cases room : xs.length < Lcap n
      · simp [costed, mapC, Except.map, appendEntry, appendBelow, guardList, room]
        rfl
      · simp [costed, mapC, Except.map, appendEntry, appendBelow, guardList, room]
  · rw [ite_eq_right inCube, ite_eq_right inCube]
    simp [mapC, Except.map]

private def consLoop {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) :
    ℕ → List (Vec n) → Comp (Answer (List (Vec n)))
  | 0, xs => Comp.pure (.ok xs)
  | t+1, xs => andThen (leafStep S d c xs) (consLoop S d c t)

def appendLoop {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) :
    ℕ → List (Vec n) → Comp (Answer (List (Vec n)))
  | 0, xs => Comp.pure (.ok xs)
  | t+1, xs => andThen (appendStep S d c xs) (appendLoop S d c t)

private theorem consLoop_snoc {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (t : ℕ) (xs : List (Vec n)) :
    consLoop S d c (t+1) xs = andThen (consLoop S d c t xs) (leafStep S d c) := by
  induction t generalizing xs with
  | zero =>
    simp only [consLoop, andThen, Comp.pure_bind]
    conv_rhs => rw [← Comp.bind_pure (leafStep S d c xs)]
    congr 1
    funext v
    cases v <;> rfl
  | succ t ih =>
    change andThen (leafStep S d c xs) (consLoop S d c (t+1)) =
      andThen (andThen (leafStep S d c xs) (consLoop S d c t)) (leafStep S d c)
    rw [andThen_assoc]
    exact congrArg (andThen (leafStep S d c xs)) (funext ih)

private theorem consLoop_rec {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (t : ℕ) :
    (Nat.rec (costed 3 (.ok [])) (fun _ acc => andThen acc (leafStep S d c)) t) =
      Comp.pay 3 (consLoop S d c t []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change andThen (Nat.rec (costed 3 (.ok [])) (fun _ acc => andThen acc (leafStep S d c)) t)
      (leafStep S d c) = _
    rw [ih, consLoop_snoc]
    exact Comp.bind_assoc _ _ _

private theorem map_reverse_loop {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (t : ℕ) (xs : List (Vec n)) :
    mapC (fun v => v.map List.reverse) (consLoop S d c t xs) =
      appendLoop S d c t xs.reverse := by
  induction t generalizing xs with
  | zero => simp [consLoop, appendLoop, mapC, Except.map]
  | succ t ih =>
    rw [consLoop, appendLoop, map_andThen, ← appendStep_reverse]
    simp only [andThen, mapC, Comp.bind_assoc, Comp.pure_bind]
    congr 1
    funext out
    cases out with
    | error e => rfl
    | ok ys => exact ih ys

theorem leaf_eq_appendLoop {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) :
    leaf S d c = Comp.pay 3 (appendLoop S d c ⌈proposals d⌉₊ []) := by
  change mapC (fun v => v.map List.reverse)
    (Nat.rec (costed 3 (.ok [])) (fun _ acc => andThen acc (leafStep S d c)) ⌈proposals d⌉₊) = _
  rw [consLoop_rec, map_pay, map_reverse_loop]
  rfl

end LinftySVP.Layered.Main.Impl.Leaf
