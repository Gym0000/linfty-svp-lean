import LinftySVP.Layered.Impl.ReduceBasis.MVParityFrontierV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open C5 SlideSteps FasterSVP.GDD26
open private C5.QueueState C5.QueueState.indexed C5.QueueState.neighbors C5.Covers C5.slot C5.position_neg C5.position_add C5.parity_neg
    C5.norm_add C5.norm_nonneg from LinftySVP.Layered.Proofs.C5.Voronoi

noncomputable def markedKeys {d} (A : Table d) (b : Bool) : Finset (ParitySpace d) := by
  classical
  exact Finset.univ.filter (fun x => ∃ z, A[(paritySlot x).val]?.join=some (z,b))

noncomputable def markedSlots {d} (A : Table d) (b : Bool) : Finset ℕ := by
  classical
  exact (Finset.range A.size).filter (fun i => ∃ z, A[i]?.join=some (z,b))

private theorem key_mem {d} {A : Table d} {b : Bool} {x : ParitySpace d} :
    x∈markedKeys A b ↔ ∃ z, A[(paritySlot x).val]?.join=some (z,b) := by
  classical
  simp [markedKeys]

theorem slots_card {d} (A : Table d) (cap : A.size=2^d) (b : Bool) :
    (markedKeys A b).card=(markedSlots A b).card := by
  classical
  let f := fun x : ParitySpace d => (paritySlot x).val
  have inj : Function.Injective f := fun _ _ eq => (paritySlot_bijective d).1 (Fin.ext eq)
  have image : (markedKeys A b).image f = markedSlots A b := by
    ext i
    rw [Finset.mem_image,markedSlots,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨cap ▸ (paritySlot x).isLt,key_mem.mp hx⟩
    · rintro ⟨lt,z,hz⟩
      obtain ⟨x,hx⟩ := (paritySlot_bijective d).2 ⟨i,cap ▸ lt⟩
      exact ⟨x,key_mem.mpr ⟨z,by simpa only [hx] using hz⟩,congrArg Fin.val hx⟩
  rw [←image,Finset.card_image_of_injective _ inj]

private theorem symmetry {m d} (B : Mat m d) {v : Coeff d} (r : Relevant B v) : Relevant B (-v) := by
  have even (z : Coeff d) : score B 0 (-z)=score B 0 z := by simp [score,C5.position_neg,normSq]
  refine ⟨neg_ne_zero.mpr r.1,?_⟩
  intro z eq notV notNeg
  have q := r.2 (-z) (by simpa only [C5.parity_neg] using eq)
    (fun h => notV (by simpa using congrArg Neg.neg h)) (fun h => notNeg (by simpa using congrArg Neg.neg h))
  simpa only [even] using q

private theorem outward {m d} (B : Mat m d) (t : Point m) (z v : Coeff d) :
    score B t z ≤ score B t (z+v) ∨ score B t z ≤ score B t (z+(-v)) := by
  let x := t+position B z
  let y := position B v
  have eq : normSq (-y)=normSq y := by simp [normSq]
  simp only [score,C5.position_add,C5.position_neg,←add_assoc]
  change normSq x ≤ normSq (x+y) ∨ normSq x ≤ normSq (x+(-y))
  rw [C5.norm_add x y,C5.norm_add x (-y),eq,dotProduct_neg]
  have nonneg := C5.norm_nonneg y
  by_cases h : 0 ≤ x ⬝ᵥ y
  · left; linarith
  · right; linarith

/-- At the actual selected queue state, each parity neighbor of a settled
key is resident. One of the two lattice orientations is an outward edge.
An unsettled neighbor is therefore included in this pop's pending scan. -/
theorem queue_frontier {m d} (B : Mat m d) (rank : FullColRank B) (V : List (Coeff d)) (facets : Facets B V)
    {t z A free lo} (st : C5.QueueState B t V z A free lo) :
    (settled A).card*(2^d-(settled A).card) ≤ 2^d*(d*(markedSlots A true).card) := by
  classical
  let S := markedKeys A false
  let P := markedKeys A true
  have edge (v : Coeff d) (relevant : v∈V) : (leaving S (digits v)).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun x => x+digits v)
    · intro x hx
      obtain ⟨old,absent⟩ := Finset.mem_filter.mp hx
      obtain ⟨u,atU⟩ := key_mem.mp old
      have addr := (C5.QueueState.indexed st).2 _ _ _ atU
      have same : digits u=x := by
        simpa only [digits_lift] using key_iff.mp (show parity u=parity (liftDigits x) from addr)
      obtain ⟨w,hw,move,par⟩ : ∃ w∈V, score B t u ≤ score B t (u+w) ∧ digits w=digits v := by
        rcases outward B t u v with pos|neg
        · exact ⟨v,relevant,pos,rfl⟩
        · exact ⟨-v,(facets.2 _).mpr (symmetry B ((facets.2 v).mp relevant)),neg,digits_neg _⟩
      obtain ⟨y,b,stored,_⟩ := C5.QueueState.neighbors st _ u atU w hw move
      have key : (paritySlot (x+digits v)).val=parity (u+w) := by
        rw [←par,←same,←digits_add,at_digits]
      change A[parity (u+w)]?.join=some (y,b) at stored
      rw [←key] at stored
      cases b with
      | false => exact False.elim (absent (key_mem.mpr ⟨y,stored⟩))
      | true => exact key_mem.mpr ⟨y,stored⟩
    · intro a _ b _ e; exact add_right_cancel e
  have bound := frontier_product B rank V facets S P.card edge
  have on : P.card=(markedSlots A true).card := slots_card A (C5.QueueState.indexed st).1 true
  rwa [slots_card A (C5.QueueState.indexed st).1 false,on] at bound

/-- Each pending key is charged for its actual score in this frozen pop.
Settled and absent fees remain in the same pop and are not needed here. -/
theorem pending_debit {m d} (B : Mat m d) (t : Point m) (A : Table d) :
    (markedSlots A true).card*arithmeticFee (width B) ≤ (popIndex B t A).work := by
  classical
  let test := fun i : ℕ => ∃ z, A[i]?.join=some (z,true)
  let fee := arithmeticFee (width B)
  have single (i : ℕ) (x : Pop.Best d) (h : test i) : fee ≤ (Pop.action B t A x i).work := by
    obtain ⟨z,hit⟩ := h
    simp only [Pop.action,hit]
    change _ ≤ 64*(width B+pwidth t+zwidth z+2)^8
    exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 8)
  have fold (xs : List ℕ) (x : Pop.Best d) :
      ((xs.filter (fun j => decide (test j))).length)*fee ≤ (xs.foldlM (Pop.action B t A) x).work := by
    induction xs generalizing x with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldlM_cons,work_bind]
      have later := ih (Pop.action B t A x i).out
      by_cases hit : test i
      · simp only [List.filter_cons,decide_eq_true_eq,hit,ite_true,List.length_cons,Nat.succ_mul]
        have initial := single i x hit
        omega
      · simpa [List.filter_cons,hit] using later.trans (Nat.le_add_left _ (Pop.action B t A x i).work)
  rw [←Pop.action_eq]
  have numbered : ((List.range A.size).filter (fun j => decide (test j))).toFinset = markedSlots A true := by
    ext i; simp [markedSlots,test]
  rw [←numbered,List.toFinset_card_of_nodup ((List.nodup_range ..).filter ..)]
  exact fold _ none

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
