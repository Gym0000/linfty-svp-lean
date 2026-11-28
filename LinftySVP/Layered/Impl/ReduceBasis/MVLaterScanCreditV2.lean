import LinftySVP.Layered.Impl.ReduceBasis.MVBasicScanV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open C5 MV SlideSteps FasterSVP.GDD26
open private C5.parity_surjective from LinftySVP.Layered.Proofs.C5.Cost

theorem target_length {m d} {B : Mat m d} {t : Point m} {L : List (Coeff d)}
    (cover : Representatives B t L) : 2^d ≤ L.length := by
  classical
  have keys : Finset.range (2^d) ⊆ (L.map parity).toFinset := by
    intro i member
    obtain ⟨z,hz⟩ := C5.parity_surjective (d := d) i (Finset.mem_range.mp member)
    obtain ⟨v,hv,p,_⟩ := cover z
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,p.trans hz⟩)
  simpa only [Finset.card_range,List.length_map] using
    (Finset.card_le_card keys).trans (List.toFinset_card_le (L.map parity))

private theorem fee_mono {x y : ℕ} (le : x ≤ y) : arithmeticFee x ≤ arithmeticFee y :=
  Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) 8)

theorem insert_credit {m r} (B : Mat m (r+1)) (i : ℕ) (L : List (Coeff r)) (A : Table (r+1)) :
    arithmeticFee (width B)*L.length ≤ (L.foldlM (layerInsert B i) A).work := by
  induction L generalizing A with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldlM_cons,work_bind,List.length_cons,Nat.mul_succ]
    have one : arithmeticFee (width B) ≤ (layerInsert B i A z).work := by
      rw [Layer.insert_model]
      exact fee_mono (by unfold Layer.entryFee; omega)
    have tail := ih (layerInsert B i A z).out
    omega

theorem pop_pending_credit {m d} (B : Mat m d) (t : Point m) (A : Table d) (j : Fin A.size)
    (z : Coeff d) (pending : A[j.val]=some (z,true)) :
    arithmeticFee (width B) ≤ (popIndex B t A).work := by
  have member : ∀ (is : List ℕ), j.val ∈ is → ∀ x : Pop.Best d,
      arithmeticFee (width B) ≤ (is.foldlM (Pop.action B t A) x).work := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro mem x
      rw [List.foldlM_cons,work_bind]
      rcases List.mem_cons.mp mem with eq|later
      · subst i
        have h : A[j.val]?.join = some (z,true) := by
          simpa only [Array.getElem?_eq_getElem j.isLt,Option.join_some] using pending
        have one : arithmeticFee (width B) ≤ (Pop.action B t A x j.val).work := by
          simp only [Pop.action,h]
          exact fee_mono (by omega)
        omega
      · exact (ih later _).trans (Nat.le_add_left ..)
  rw [←Pop.action_eq]
  exact member _ (List.mem_range.mpr j.isLt) none

/-- Sufficient room for the scan even if only one slot is pending. The
positive branch's score and the visits of its neighbours retain their
own numerical allowances. -/
theorem pending_scan_credit {m d} (B : Mat m d) (t : Point m) (A : Table d) (j : Fin A.size)
    (z : Coeff d) (pending : A[j.val]=some (z,true)) (cap : A.size ≤ (width B+2)^8) :
    2*(9+14*A.size) ≤ (popIndex B t A).work := by
  have funds := pop_pending_credit B t A j z pending
  change 64*(width B+2)^8 ≤ _ at funds
  have pos := Nat.one_le_pow 8 (width B+2) (by omega)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
