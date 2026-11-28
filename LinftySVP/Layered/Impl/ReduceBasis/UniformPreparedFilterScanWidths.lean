import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterKeyWidths
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMemberDebitV2

/-! Widths for the sorted filter scan, including the membership prefix
appearing in the budget of a zero score. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing
open MV.Filter (acceptKey compareMember memberPrefix signedList)
open private UniformPrepared.memberTest UniformPrepared.memberArgs from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterMember
open private UniformPrepared.orderedValues UniformPrepared.scanPrefix UniformPrepared.scanKey from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterScanV3
open private UniformPrepared.scanEntryOps from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterV3

private theorem member_stats {m d S} (B : Mat m d) (q : ℚ) (z : Coeff d) (xs : List (Coeff d)) (wb : width B≤S)
    (zw : zwidth z≤S) (small : ∀ x∈xs,zwidth x≤S) (yes : Bool) :
    let r := xs.foldlM (compareMember B (q,z)) yes
    r.localOps ≤ xs.length*arithmeticFee (3*S) ∧ r.peak≤3*S := by
  induction xs generalizing yes with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons x xs ih =>
    let a := compareMember B (q,z) yes x
    have tail := ih (fun v h => small v (List.mem_cons_of_mem _ h)) a.out
    have wx : width B+zwidth z+zwidth x≤3*S := by have := small x List.mem_cons_self; omega
    have fee : arithmeticFee (width B+zwidth z+zwidth x)≤arithmeticFee (3*S) := by unfold arithmeticFee; gcongr
    rw [List.foldlM_cons]
    change arithmeticFee (width B+zwidth z+zwidth x)+(xs.foldlM (compareMember B (q,z)) a.out).localOps ≤ (xs.length+1)*_ ∧
      max (width B+zwidth z+zwidth x) (xs.foldlM (compareMember B (q,z)) a.out).peak ≤ _
    rw [Nat.succ_mul]; exact ⟨by omega,max_le wx tail.2⟩

theorem memberWords_le {m d S} (B : Mat m d) (z x : Coeff d) (q : ℚ) (ops pk : ℕ) (wb : width B≤S)
    (hm : 1+2*m≤S) (zw : zwidth z≤S) (xw : zwidth x≤S) (qw : Rational.Width q (scoreCap m d S))
    (ow : ops.size≤32*(S+8)) (pw : pk.size≤32*(S+8)) : memberWords B z x q ops pk ≤ slotCap m d S := by
  let y := (2:ℤ) • x-z
  have yw : zwidth y ≤ 3*S := (Filter.difference_width x z).trans (by omega)
  have yW := scoreCap_zero B y wb hm (by omega)
  have K : 1 ≤ scoreCap m d S := (by omega : 1≤16*(4*S+8)).trans (scoreCap_small m d S)
  have comp := scalar_image_width UniformPrepared.memberTest (UniformPrepared.memberArgs q (C5.score B 0 y)) K (by
    simp only [UniformPrepared.memberArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨qw.num, qw.den, yW.num, yW.den⟩)
  change _ ≤ max (2*(2*scoreCap m d S)+1) (max (2*(2*scoreCap m d S)+1) (bits 0)) at comp
  have zero : bits (0:ℤ)=0 := rfl
  have org := scoreCap_origin (m:=m) (d:=d) (S:=S) (W:=width B+zwidth y) (by omega)
  have coeff := scoreCap_coeff (m:=m) (S:=S) x (by omega)
  let C := width B+zwidth z+zwidth x
  have cw : C.size≤3*S := (UniformVEnumIn.size_le_self C).trans (by dsimp [C]; omega)
  have bill := billBudget_width_le C ops pk (W:=32*(S+8)) (by omega) (by omega) ow pw
  change max (max (differenceWords x z) (originWords m d (width B+zwidth y))) (max (max (coeffWords x) C.size)
    (max (billBudget C ops pk).width (scalarTrace UniformPrepared.memberTest (registerImage (UniformPrepared.memberArgs q (C5.score B 0 y)))).2.width)) ≤ _
  change zwidth ((2:ℤ) • x-z) ≤ 3*S at yw
  unfold differenceWords slotCap
  omega

theorem testWords_le {m d S} (B : Mat m d) (vs : List (Coeff d)) (z : Coeff d) (q : ℚ) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (zw : zwidth z≤S) (qw : Rational.Width q (scoreCap m d S))
    (small : ∀ v∈vs,zwidth v≤S) (len : vs.length.size≤S) (ow : ops.size≤S) (pw : pk.size≤S) :
    testWords B vs (q,z) ops pk ≤ slotCap m d S := by
  have c := scoreCap_coeff (m:=m) (S:=S) z (by omega)
  have q' := wq_le_twice qw
  have members : membersWords B z q vs ops pk ≤ slotCap m d S := by
    apply max_le
    · unfold slotCap; omega
    · apply Finset.sup_le
      intro i _
      let xs := vs.take i.val
      let r := xs.foldlM (compareMember B (q,z)) true
      have stats := member_stats B q z xs wb zw (fun v h => small v (List.mem_of_mem_take h)) true
      have count : xs.length.size≤S := (Nat.size_le_size (List.length_take_le .. |>.trans i.isLt.le)).trans len
      have o := entries_bills ow count le_rfl stats.1
      have p := (UniformVEnumIn.size_le_self r.peak).trans stats.2
      have pkW : (max pk r.peak).size≤32*(S+8) := by rw [nat_size_max]; omega
      unfold memberPrefix
      rw [Face.fold_run]
      exact memberWords_le B z vs[i] q _ _ wb hm zw (small _ (List.getElem_mem i.isLt)) qw o pkW
  change max (max (UniformPreparedScore.wq q) (coeffWords z)) (max (membersWords B z q vs ops pk) (max (max 1 vs.length.size) (zwidth z))) ≤ _
  unfold slotCap at *; omega

private theorem scan_shape {m d S} (B : Mat m d) (ks : List (Filter.Scored d)) (vs : List (Coeff d))
    (old : ∀ v∈vs,zwidth v≤S) (small : ∀ k∈ks,zwidth k.2≤S) :
    let r := ks.foldlM (acceptKey B) vs
    r.out.length≤vs.length+ks.length ∧ ∀ v∈r.out,zwidth v≤S := by
  induction ks generalizing vs with
  | nil => exact ⟨le_rfl,old⟩
  | cons k ks ih =>
    let ys := (acceptKey B vs k).out
    have either : ys=vs ∨ ys=k.2::vs := by
      dsimp only [ys,acceptKey]; split
      · exact Or.inl rfl
      · change (if _ then _ else _) = _ ∨ _
        split <;> simp_all [Bind.bind,Pure.pure,paid]
    have yn : ys.length≤vs.length+1 := by rcases either with e|e <;> rw [e] <;> simp
    have all : ∀ v∈ys,zwidth v≤S := by
      rcases either with e|e <;> rw [e]
      · exact old
      · intro v h; rcases List.mem_cons.mp h with rfl|hh
        · exact small _ List.mem_cons_self
        · exact old _ hh
    have tail := ih ys all (fun x h => small x (List.mem_cons_of_mem _ h))
    rw [List.foldlM_cons]
    exact ⟨by change (ks.foldlM (acceptKey B) ys).out.length≤vs.length+(ks.length+1); omega,tail.2⟩

theorem scanWords_le {m d S} (B : Mat m d) (vs : List (Coeff d)) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (small : ∀ v∈vs,zwidth v≤S) (len : vs.length.size≤S)
    (ow : (ops+((UniformPrepared.orderedValues B vs).foldlM (acceptKey B) []).localOps).size≤S)
    (pw : (max pk ((UniformPrepared.orderedValues B vs).foldlM (acceptKey B) []).peak).size≤S) :
    scanWords B vs ops pk ≤ slotCap m d S := by
  let ks := UniformPrepared.orderedValues B vs
  have perm := List.mergeSort_perm (vs.map (Filter.keyed B)) Filter.order
  have kl : ks.length=vs.length := perm.length_eq.trans (List.length_map ..)
  have words (k : Filter.Scored d) (h : k∈ks) : zwidth k.2≤S ∧ Rational.Width k.1 (scoreCap m d S) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp h)
    have sw := small z hz
    exact ⟨sw,scoreCap_zero B z wb hm (by omega)⟩
  apply max_le
  · unfold slotCap; omega
  · apply Finset.sup_le
    intro i hi
    have ii : i<ks.length := kl ▸ Finset.mem_range.mp hi
    let st := UniformPrepared.scanPrefix B vs ops pk i
    let k := ks[i]
    have key : UniformPrepared.scanKey B vs i=k := by change (ks[i]?).getD _ = _; simp [ii,k]
    have shape := scan_shape B (ks.take i) [] (S:=S) (by simp) (fun x h => (words _ (List.mem_of_mem_take h)).1)
    have sz : st.out.length ≤ vs.length := by
      have bound : st.out.length ≤ (ks.take i).length := by
        change ((ks.take i).foldlM (acceptKey B) []).out.length ≤ _
        simpa only [List.length_nil,Nat.zero_add] using shape.1
      exact bound.trans ((List.length_take_le i ks).trans (ii.le.trans kl.le))
    have preBills :=  fold_prefix_bills (acceptKey B) ks (⟨[],ops,[],pk⟩ : Run (List (Coeff d))) i
    simp only [Face.fold_run,UniformVEnumIn.bind_localOps,UniformVEnumIn.bind_peak] at preBills
    have o : st.localOps.size≤S := (Nat.size_le_size preBills.1).trans ow
    have p : st.peak.size≤S := (Nat.size_le_size preBills.2).trans pw
    have kw := words _ (List.getElem_mem ii)
    rw [key]
    exact testWords_le B st.out k.2 k.1 _ _ wb hm kw.1 kw.2 (shape.2) ((Nat.size_le_size sz).trans len) o p

theorem filterWords_le {m d S} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (hd : d≤S) (zs : ∀ z∈L,zwidth z≤S) (len : (2*L.length+1).size≤S)
    (ow : (ops+(filterFacets B L).localOps).size≤S) (pw : (max pk (filterFacets B L).peak).size≤S) :
    filterWords B L ops pk ≤ slotCap m d S := by
  let vs := signedList L
  let k := Filter.keyBits B vs
  let o := ops+Filter.cost B vs
  let b := UniformPrepared.scanEntryOps B vs ops
  let p := max pk (Filter.peakWidth B vs)
  let t := Filter.scanRun B L
  have vl : vs.length=2*L.length := Filter.signed_length L
  have sz : vs.length.size≤S := (Nat.size_le_size (by omega : vs.length≤2*L.length+1)).trans len
  have small := signed_widths L zs
  have stats := keyStats B vs wb hm small
  have mod := Filter.filter_model B L
  have keys : (Filter.keyedList B L).length=vs.length := List.length_map ..
  rw [mod] at ow pw
  change (ops+(Filter.cost B vs+Filter.sortingFee _ k d+t.localOps)).size≤S at ow
  change (max pk (max (Filter.peakWidth B vs) t.peak)).size≤S at pw
  rw [keys] at ow
  have exactO : (b+t.localOps).size≤S := by dsimp only [b,UniformPrepared.scanEntryOps]; simpa only [Nat.add_assoc] using ow
  have exactP : (max p t.peak).size≤S := by dsimp only [p]; simpa only [max_assoc] using pw
  have op : o.size≤S := (Nat.size_le_size (show o≤ops+(Filter.cost B vs+Filter.sortingFee vs.length k d+t.localOps) by dsimp only [o]; omega)).trans ow
  have ki := keysWords_le B L ops pk wb hm zs len ((Nat.size_le_size (Nat.le_add_right ..)).trans op)
    ((Nat.size_le_size (le_max_left ..)).trans pw)
  have so := sortChargeWords_le vs.length k o sz hd stats.2.2 (by omega)
  have scan := scanWords_le B vs b p wb hm small sz exactO exactP
  have sort : sortKeyWidth B vs ≤ 2*scoreCap m d S :=
    Finset.sup_le fun (i : Fin vs.length) _ => wq_le_twice (scoreCap_zero B vs[i] wb hm
      ((small _ (List.getElem_mem i.isLt)).trans (by omega)))
  have count := Filter.filter_size B L
  rw [mod] at count
  change t.out.length ≤ 2*L.length at count
  have countW : t.out.length.size≤S := (Nat.size_le_size (show t.out.length≤2*L.length+1 by omega)).trans len
  change max (keysWords B L ops pk) (max (sortChargeWords vs.length d k o) (max (2*sortKeyWidth B vs+1) (max (scanWords B vs b p) t.out.length.size))) ≤ _
  unfold slotCap at *; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
