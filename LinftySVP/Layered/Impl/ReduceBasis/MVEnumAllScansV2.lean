import LinftySVP.Layered.Impl.ReduceBasis.MVQueueFrontierV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open C5 SlideSteps FasterSVP.GDD26
open private C5.QueueState C5.QueueState.indexed C5.QueueState.outside
    C5.pop_spec C5.PopSpec C5.slot C5.queue_pop C5.queue_initial C5.PendingAbove C5.parity_bound
    from LinftySVP.Layered.Proofs.C5.Voronoi
open private around_bound none_settled set_pending mem_settled
    from LinftySVP.Layered.Impl.ReduceBasis.MVEnumPopCreditV2

private def cuts (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cuts N k + (N-(k+1))*(k+1)

private theorem cuts_formula (N k : ℕ) (cap : k≤N) :
    6*cuts N k + k*(k+1)*(2*k+1) = 3*N*k*(k+1) := by
  induction k with
  | zero => simp [cuts]
  | succ k ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le cap
    rw [cuts,Nat.add_sub_cancel_left]
    nlinarith only [ih (by omega)]

private theorem full_cuts (N : ℕ) (pos : 0<N) :
    6*cuts N N = N*((N-1)*(N+1)) := by
  have e := cuts_formula N N le_rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] at *
  nlinarith only [e]

private theorem coverage_count {m d} (B : Mat m d) (V : List (Coeff d)) {t seed A free lo}
    (st : C5.QueueState B t V seed A free lo) (sub : free ⊆ Finset.range (2^d)) :
    2^d ≤ (settled A).card+free.card := by
  classical
  have inc : Finset.range (2^d) \ free ⊆ settled A := by
    intro j hj
    obtain ⟨hit,old⟩ := Finset.mem_sdiff.mp hj
    have inside := Finset.mem_range.mp hit
    obtain ⟨v,h⟩ := C5.QueueState.outside st j inside old
    exact (mem_settled A).mpr ⟨(C5.QueueState.indexed st).1 ▸ inside,v,h⟩
  have bound := Finset.card_le_card inc
  have eq := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_range] at eq
  omega

private theorem sequence_credit {m d} (B : Mat m d) (rank : FullColRank B) (V : List (Coeff d)) (facets : Facets B V)
    (t : Point m) (seed : Coeff d) (k : ℕ) (A : Table d) (free : Finset ℕ) (lo : ℚ)
    (st : C5.QueueState B t V seed A free lo) (freeSub : free ⊆ Finset.range (2^d)) (num : free.card=k)
    (earlier : (settled A).card+k ≤ 2^d) (finalTable : 2^d ≤ (tableValues (enumerateLoop B V t k A).out).length) :
    cuts (2^d) k*arithmeticFee (width B) ≤ (2^d*d)*popDebits B V t k A := by
  induction k generalizing A free lo with
  | zero => simp [cuts]
  | succ k ih =>
    let N := 2^d
    have idx := C5.QueueState.indexed st
    have size : A.size=N := idx.1
    have exactCount := coverage_count B V st freeSub
    have doneCount : (settled A).card=N-(k+1) := by dsimp only [N]; omega
    have restCount : N-(settled A).card=k+1 := by dsimp only [N]; omega
    have spec := C5.pop_spec B t A
    cases best : (popIndex B t A).out with
    | none =>
      rw [show (enumerateLoop B V t (k+1) A).out=A by rw [stopped_model B V t k A best]] at finalTable
      have full := none_settled B t A (size ▸ finalTable) best
      omega
    | some item =>
      obtain ⟨j,q,z⟩ := item
      rw [best] at spec
      obtain ⟨old,rfl,minimal⟩ := spec
      obtain rfl : parity z=j := idx.2 _ _ _ old
      have lowest : C5.PendingAbove B t A (score B t z) := by
        intro i w active
        have parity := idx.2 _ _ _ active
        exact minimal i (List.mem_range.mpr (size ▸ parity ▸ C5.parity_bound w)) w active
      obtain ⟨member,next⟩ := C5.queue_pop B t V seed A free lo st z old lowest
      let T := (around B V t A (parity z) (score B t z) z).out
      have near := around_bound B V t A (parity z) (score B t z) z
      change T.size=A.size ∧ (settled T).card≤(settled A).card+1 at near
      have rem : (free.erase (parity z)).card=k := by rw [Finset.card_erase_of_mem member,num]; omega
      rw [more_model B V t k A (parity z) (score B t z) z best] at finalTable
      have later := ih T _ _ next ((Finset.erase_subset ..).trans freeSub) rem (by omega) finalTable
      have frontier := queue_frontier B rank V facets st
      change (settled A).card*(N-(settled A).card) ≤ N*(d*(markedSlots A true).card) at frontier
      rw [restCount,doneCount] at frontier
      let fee := arithmeticFee (width B)
      have first : ((N-(k+1))*(k+1))*fee ≤ (N*d)*(popIndex B t A).work := by
        calc
          _ ≤ (N*(d*(markedSlots A true).card))*fee := Nat.mul_le_mul_right _ frontier
          _ = (N*d)*((markedSlots A true).card*fee) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (pending_debit B t A)
      rw [cuts,popDebits,best]
      change (cuts N k+(N-(k+1))*(k+1))*fee ≤ (N*d)*((popIndex B t A).work+popDebits B V t k T)
      rw [Nat.add_mul,Nat.mul_add (N*d)]
      exact Nat.add_le_add later first |>.trans_eq (Nat.add_comm ..)

theorem all_pop_credit {m d} (B : Mat m d) (rank : FullColRank B) (V : List (Coeff d)) (facets : Facets B V)
    (t : Point m) (z : Coeff d) (seed : InCell B 1 (t+position B z)) :
    let N := 2^d
    let A := (Array.replicate N (none : Option (Coeff d × Bool))).setIfInBounds (parity z) (some (z,true))
    2*(9+14*N)*N ≤ popDebits B V t N A := by
  intro N A
  by_cases hd : d=0
  · subst d; exact full_enum_pop_credit B rank V facets t z seed (by rw [pow_zero]; exact Nat.one_le_pow _ _ (by omega))
  have nz : 0<d := Nat.pos_of_ne_zero hd
  have many : 2≤N := Nat.one_lt_two_pow hd
  have full : N ≤ (tableValues (enumerateLoop B V t N A).out).length :=
    SlideOracleV2.target_length (enumerate_seeded rank facets t z seed)
  have zero : (settled A).card=0 := by
    apply Nat.eq_zero_of_le_zero
    have sub := Finset.card_le_card (set_pending (Array.replicate N none) (parity z) z)
    have empty : settled (Array.replicate N (none : Option (Coeff d × Bool)))=∅ := by
      ext i; by_cases lt : i<N <;> simp [mem_settled,lt]
    simpa only [empty,Finset.card_empty] using sub
  have total := sequence_credit B rank V facets t z N A (Finset.range N) (score B t z)
    (C5.queue_initial B t V z) (by rfl) (Finset.card_range N) (by rw [zero]; omega) full
  let bill := popDebits B V t N A
  let fee := arithmeticFee (width B)
  change cuts N N * fee ≤ N*d*bill at total
  have cubic := full_cuts N (by omega)
  have units : 400*d ≤ fee := by
    have w : d ≤ width B := by unfold C5.width; omega
    have pow := Nat.pow_le_pow_right (show 0<width B+2 by omega) (by decide : 3≤8)
    change _ ≤ 64*(width B+2)^8
    apply le_trans _ (Nat.mul_le_mul_left 64 pow)
    nlinarith only [w,Nat.zero_le ((width B)^2),Nat.zero_le ((width B)^3)]
  have polynomial : 6*(2*(9+14*N)*N) ≤ 400*((N-1)*(N+1)) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le many
    rw [hn,show 2+n-1=n+1 by omega]; ring_nf; omega
  have booked : N*((N-1)*(N+1))*fee ≤ 6*(N*d*bill) := by
    rw [←cubic]; nlinarith only [total]
  have amort : ((N-1)*(N+1))*fee ≤ 6*d*bill := by
    apply Nat.le_of_mul_le_mul_left (c := N) _ (by omega)
    nlinarith only [booked]
  apply Nat.le_of_mul_le_mul_left (c := 6*d) _ (by positivity)
  calc
    _ = d*(6*(2*(9+14*N)*N)) := by ring
    _ ≤ d*(400*((N-1)*(N+1))) := Nat.mul_le_mul_left _ polynomial
    _ = ((N-1)*(N+1))*(400*d) := by ring
    _ ≤ ((N-1)*(N+1))*fee := Nat.mul_le_mul_left _ units
    _ ≤ _ := amort

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
