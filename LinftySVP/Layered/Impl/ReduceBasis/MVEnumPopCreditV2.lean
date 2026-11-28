import LinftySVP.Layered.Impl.ReduceBasis.MVLaterScanCreditV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open C5 SlideSteps FasterSVP.GDD26
open private C5.pop_spec C5.PopSpec C5.slot from LinftySVP.Layered.Proofs.C5.Voronoi

noncomputable def settled {d} (A : Table d) : Finset ℕ := by
  classical
  exact (Finset.range A.size).filter (fun i => ∃ z, A[i]?.join = some (z,false))

private theorem mem_settled {d i} (A : Table d) :
    i ∈ settled A ↔ i<A.size ∧ ∃ z, A[i]?.join=some (z,false) := by
  classical
  simp [settled]

private theorem set_pending {d} (A : Table d) (i : ℕ) (x : Coeff d) :
    settled (A.setIfInBounds i (some (x,true))) ⊆ settled A := by
  intro j member
  obtain ⟨lt,z,h⟩ := (mem_settled _).mp member
  have hj : j<A.size := by simpa using lt
  rw [Array.getElem?_setIfInBounds] at h
  by_cases eq : i=j
  · subst i; simp [hj] at h
  · exact (mem_settled A).mpr ⟨hj,z,by simpa [eq] using h⟩

private theorem mark {d} (A : Table d) (i : ℕ) (x : Coeff d) :
    settled (A.setIfInBounds i (some (x,false))) ⊆ insert i (settled A) := by
  intro j member
  by_cases eq : i=j
  · subst j; exact Finset.mem_insert_self .. 
  · obtain ⟨lt,z,h⟩ := (mem_settled _).mp member
    exact Finset.mem_insert_of_mem ((mem_settled A).mpr ⟨by simpa using lt,z,by
      simpa [Array.getElem?_setIfInBounds,eq] using h⟩)

private theorem around_bound {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m)
    (A : Table d) (j : ℕ) (q : ℚ) (z : Coeff d) :
    let T := (around B V t A j q z).out
    T.size=A.size ∧ (settled T).card ≤ (settled A).card+1 := by
  have scan (xs : List (Coeff d)) (T : Table d) :
      let F := (xs.foldlM (relax B t z q) T).out
      F.size=T.size ∧ settled F ⊆ settled T := by
    induction xs generalizing T with
    | nil => exact ⟨rfl,fun _ h => h⟩
    | cons x xs ih =>
      rw [List.foldlM_cons]
      let N := (relax B t z q T x).out
      have sub : settled N ⊆ settled T := by
        dsimp only [N]; rw [Relax.model_eq]
        change settled (Relax.resultTable B t q T (z+x)) ⊆ settled T
        unfold Relax.resultTable; split
        · exact set_pending ..
        · rfl
      exact ⟨(ih N).1.trans (relax_size ..),(ih N).2.trans sub⟩
  let marked := A.setIfInBounds j (some (z,false))
  have step := scan V marked
  exact ⟨step.1.trans (Array.size_setIfInBounds ..),
    ((Finset.card_le_card step.2).trans (Finset.card_le_card (mark A j z))).trans (Finset.card_insert_le j _)⟩

/-- If an extraction fails while its final table represents all classes,
every slot was already settled. -/
private theorem none_settled {m d} (B : Mat m d) (t : Point m) (A : Table d)
    (cover : A.size ≤ (tableValues A).length) (stop : (popIndex B t A).out=none) :
    (settled A).card = A.size := by
  have eq : (A.toList.filterMap (fun v => v.map Prod.fst)).length=A.toList.length :=
    Nat.le_antisymm (List.length_filterMap_le ..) cover
  have absent := C5.pop_spec B t A
  rw [stop] at absent
  have all : settled A=Finset.range A.size := by
    ext j
    rw [mem_settled,Finset.mem_range]
    refine ⟨And.left,fun hj => ⟨hj,?_⟩⟩
    have mem : A[j] ∈ A.toList := List.getElem_mem (by simpa using hj : j<A.toList.length)
    have live := (List.filterMap_length_eq_length.mp eq) _ mem
    rcases val : A[j] with _|⟨z,b⟩
    · simp [val] at live
    · have atSlot : A[j]?.join=some (z,b) := by simp [hj,val]
      cases b with
      | false => exact ⟨z,atSlot⟩
      | true => exact (absent j (List.mem_range.mpr hj) z atSlot).elim
  rw [all,Finset.card_range]

/-- Only the frozen pop debits of the selected recursion, leaving every
relaxation and terminal fee available to its own physical segment. -/
def popDebits {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) : ℕ → Table d → ℕ
  | 0, _ => 0
  | n+1, A =>
    let head := popIndex B t A
    head.work + match head.out with
    | none => 0
    | some (j,q,z) => popDebits B V t n (around B V t A j q z).out

theorem populated_scans {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m)
    (fuel : ℕ) (A : Table d) (left : (settled A).card+fuel ≤ A.size)
    (full : A.size ≤ (tableValues (enumerateLoop B V t fuel A).out).length)
    (room : A.size ≤ (width B+2)^8) :
    2*(9+14*A.size)*fuel ≤ popDebits B V t fuel A := by
  induction fuel generalizing A with
  | zero => simp [popDebits]
  | succ k ih =>
    cases event : (popIndex B t A).out with
    | none =>
      have eq : (enumerateLoop B V t (k+1) A).out=A := by rw [stopped_model B V t k A event]
      rw [eq] at full
      have := none_settled B t A full event
      omega
    | some x =>
      obtain ⟨j,q,z⟩ := x
      have spec := C5.pop_spec B t A
      rw [event] at spec
      have hit : A[j]?.join=some (z,true) := spec.1
      have inside : j<A.size := by
        by_contra! bad; simp [Array.getElem?_eq_none bad] at hit
      have indexed : A[j]=some (z,true) := by simpa [inside] using hit
      have now := SlideOracleV2.pending_scan_credit B t A ⟨j,inside⟩ z indexed room
      let T := (around B V t A j q z).out
      obtain ⟨size,marking⟩ := around_bound B V t A j q z
      change T.size=A.size at size
      change (settled T).card ≤ (settled A).card+1 at marking
      rw [more_model B V t k A j q z event] at full
      have later := ih T (by omega) (by simpa only [size,T] using full) (size ▸ room)
      rw [popDebits,event,Nat.mul_succ]
      change 2*(9+14*A.size)*k+2*(9+14*A.size) ≤ (popIndex B t A).work+popDebits B V t k T
      rw [size] at later
      omega

theorem full_enum_pop_credit {m d} (B : Mat m d) (rank : FullColRank B) (V : List (Coeff d))
    (facets : Facets B V) (t : Point m) (z : Coeff d) (seed : InCell B 1 (t+position B z))
    (room : 2^d ≤ (width B+2)^8) :
    let N := 2^d
    let A := (Array.replicate N (none : Option (Coeff d × Bool))).setIfInBounds (parity z) (some (z,true))
    2*(9+14*N)*N ≤ popDebits B V t N A := by
  intro N A
  have cover := SlideOracleV2.target_length (enumerate_seeded rank facets t z seed)
  have full : N ≤ (tableValues (enumerateLoop B V t N A).out).length := cover
  have cap : A.size=N := by simp [A]
  have emptySettled : settled (Array.replicate N (none : Option (Coeff d × Bool))) = ∅ := by
    ext j; by_cases hj : j<N <;> simp [mem_settled,Array.getElem?_replicate,hj]
  have zero := Finset.card_le_card (set_pending (Array.replicate N none) (parity z) z)
  rw [emptySettled,Finset.card_empty] at zero
  change (settled A).card ≤ 0 at zero
  exact cap ▸ populated_scans B V t N A (by omega) (cap ▸ full) (cap ▸ room)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
