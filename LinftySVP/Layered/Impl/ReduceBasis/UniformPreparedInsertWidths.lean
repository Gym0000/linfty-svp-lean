import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSlotWidths

/-! Every insertion prefix keeps its table capacity and contains only
previously admitted vectors and the joined vector for the current layer. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformVEnumIn (TableW)
open private C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi

theorem joined_width {r} (v : Coeff r) (i : ℕ) : zwidth (Layer.joinedVector v i) = zwidth v+i.size+1 := by
  simp [Layer.joinedVector,zwidth,Fin.sum_univ_castSucc,add_assoc]

theorem insertPrefix_table {m r S} (B : Mat m (r+1)) (A : Table (r+1)) (i ops pk : ℕ) (L : List (Coeff r))
    (valid : TableW A S) (new : ∀ v∈L, zwidth (Layer.joinedVector v i)≤S) (k : ℕ) (hk : k≤L.length) :
    let x := Layer.insertPrefix B i L A ops pk k
    TableW x.out S ∧ x.out.size=A.size := by
  induction k with
  | zero => exact ⟨valid,rfl⟩
  | succ k ih =>
    let ix : Fin L.length := ⟨k,hk⟩
    let st := Layer.insertPrefix B i L A ops pk k
    have prev : TableW st.out S ∧ st.out.size=A.size := ih (by omega)
    have one : TableW (layerInsert B i st.out L[ix]).out S ∧ (layerInsert B i st.out L[ix]).out.size=A.size := by
      refine ⟨?_,(Layer.same_size B i st.out L[ix]).trans prev.2⟩
      rw [Layer.insert_model]
      dsimp only [C5.arithmetic,Layer.insertResult]
      split
      · exact prev.1.set _ false (new L[ix] (List.getElem_mem ix.isLt))
      · exact prev.1
    have next : Layer.insertPrefix B i L A ops pk (k+1) = (st >>= fun T => layerInsert B i T L[ix]) :=
      Layer.insertPrefix_next B i L A ops pk ix
    rw [next]
    exact one

theorem insertPrefix_full {m r} (B : Mat m (r+1)) (A : Table (r+1)) (i ops pk : ℕ) (L : List (Coeff r)) :
    let all := L.foldlM (layerInsert B i) A
    Layer.insertPrefix B i L A ops pk L.length = ⟨all.out,ops+all.localOps,all.calls,max pk all.peak⟩ := by
  unfold Layer.insertPrefix
  rw [List.take_length,Face.fold_run]; rfl

theorem prior_probe {m d S} (B : Mat m d) (A : Table d) (z : Coeff d) (j : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (zw : zwidth z≤S) (tab : TableW A S) :
    priorWords B z A[j]?.join ≤ slotCap m d S ∧ Relax.priorWidth A[j]?.join ≤ S := by
  cases h : A[j]?.join with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some y =>
    obtain ⟨v,b⟩ := y
    have hj : j < A.size := by
      by_contra! bad
      rw [Array.getElem?_eq_none bad] at h; contradiction
    have word := tab v (UniformVEnumIn.mem_tableValues A ⟨j,hj⟩ (by simpa [hj] using h))
    exact ⟨occupiedWords_le B z v wb hm zw word,word⟩

theorem insertWords_le {m r S} (B : Mat m (r+1)) (A : Table (r+1)) (i ops pk : ℕ) (L : List (Coeff r))
    (wb : width B≤S) (hm : 1+2*m≤S) (hd : r+1≤S) (tab : TableW A S)
    (new : ∀ v∈L, zwidth (Layer.joinedVector v i)≤S) (iw : i.size≤S)
    (size : A.size.size≤S) (len : L.length.size≤S)
    (ow : (ops+(L.foldlM (layerInsert B i) A).localOps).size≤S)
    (pw : (max pk (L.foldlM (layerInsert B i) A).peak).size≤S) :
    insertWords B A i ops pk L ≤ slotCap m (r+1) S := by
  have rd := (UniformVEnumIn.size_le_self (r+1)).trans hd
  have cap1 : S ≤ slotCap m (r+1) S := by unfold slotCap; omega
  apply max_le
  · change max 1 (max L.length.size (r+1).size) ≤ _; omega
  · apply Finset.sup_le
    intro j hj
    let st := Layer.insertPrefix B i L A ops pk j.val
    let v := L[j]
    let z := Layer.joinedVector v i
    have zW : zwidth z≤S := new _ (List.getElem_mem j.isLt)
    have vz := joined_width v i
    change zwidth z=_ at vz
    obtain ⟨valid,capacity⟩ := insertPrefix_table B A i ops pk L tab new j.val j.isLt.le
    have mono := fold_prefix_bills (layerInsert B i) L (⟨A,ops,[],pk⟩ : Run (Table (r+1))) j.val
    have full := insertPrefix_full B A i ops pk L
    simp only [Layer.insertPrefix,List.take_length] at full
    dsimp only at mono
    rw [full] at mono
    have so : st.localOps.size≤S := (Nat.size_le_size mono.1).trans ow
    have sp : st.peak.size≤S := (Nat.size_le_size mono.2).trans pw
    obtain ⟨prior,priorW⟩ := prior_probe B st.out z (C5.parity z) wb hm zW valid
    let K := Layer.entryFee B st.out z
    have fee : K≤3*S := by dsimp [K,Layer.entryFee]; omega
    have Ks := (UniformVEnumIn.size_le_self K).trans fee
    have bill := billBudget_width_le K _ _ (W:=3*S+7) (by omega) (by omega) (by omega : st.localOps.size≤3*S+7)
      (by omega : st.peak.size≤3*S+7)
    have par := Nat.size_le_size (C5.parity_bound z).le
    rw [Nat.size_pow] at par
    have total := ModelWidths.nat_size_add st.out.size (C5.parity z)
    have plus := ModelWidths.nat_size_add (st.out.size+C5.parity z) 1
    have sizeSt : st.out.size.size≤S := capacity ▸ size
    have one : (1:ℕ).size=1 := rfl
    have cw := scoreCap_coeff (m:=m) (S:=S) z (by omega)
    change max (max (max (max i.size (zwidth v)) (max ((r+1).size+(r+1)+zwidth z+1) (coeffWords z)))
      (max 2 (max (st.out.size+C5.parity z+1).size (priorWords B z st.out[C5.parity z]?.join))))
      (max (billBudget K st.localOps st.peak).width (max K.size (zwidth z))) ≤ _
    unfold slotCap at *
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
