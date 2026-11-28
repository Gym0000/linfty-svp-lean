import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSlotWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing
open ModelWidths (nat_size_add nat_size_power)
open private UniformPrepared.bumpTail UniformPrepared.bumpArgs from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterRecords
open private UniformPrepared.sortOps UniformPrepared.sortArgs from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterStart
open private UniformPrepared.itemKeyWords UniformPrepared.beforeKey from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterKeysV3
set_option linter.unusedSimpArgs false

theorem arithmeticFee_size (a : ℕ) : (arithmeticFee a).size ≤ 8*(a+2)+8 := by
  have h := Encoding.natSize_mul_le 64 ((a+2)^8)
  rw [show (64:ℕ).size=7 from rfl] at h
  have q := nat_size_power (a+2) 8
  have s := UniformVEnumIn.size_le_self (a+2)
  dsimp only [arithmeticFee]; omega

theorem nat_size_max (a b : ℕ) : (max a b).size = max a.size b.size := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (Nat.size_le_size h)]
  · rw [max_eq_left h,max_eq_left (Nat.size_le_size h)]

theorem keyStats {m d S} (B : Mat m d) (L : List (Coeff d)) (wb : width B≤S) (hm : 1+2*m≤S) (zs : ∀ z∈L,zwidth z≤S) :
    Filter.cost B L ≤ L.length*arithmeticFee (2*S) ∧ Filter.peakWidth B L ≤ 2*S ∧ Filter.keyBits B L ≤ 2*scoreCap m d S := by
  have linear : Filter.cost B L ≤ L.length*arithmeticFee (2*S) ∧ Filter.peakWidth B L ≤ 2*S := by
    induction L with
    | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | cons z L ih =>
      obtain ⟨a,b⟩ := ih fun v h => zs v (List.mem_cons_of_mem _ h)
      have small : width B+zwidth z ≤ 2*S := by have := zs z List.mem_cons_self; omega
      have fee : arithmeticFee (width B+zwidth z) ≤ arithmeticFee (2*S) := by unfold arithmeticFee; gcongr
      change arithmeticFee (width B+zwidth z) + Filter.cost B L ≤ (L.length+1)*_ ∧ max (width B+zwidth z) (Filter.peakWidth B L) ≤ _
      rw [Nat.succ_mul]; omega
  refine ⟨linear.1,linear.2,?_⟩
  let K := scoreCap m d S
  change ((L.map (Filter.keyed B)).foldl (fun a v => max a (UniformPreparedScore.wq v.1)) 1) ≤ 2*K
  refine List.foldlRecOn (motive := fun (n : ℕ) => n ≤ 2*K) _ _ ?_ ?_
  · have := scoreCap_small m d S; dsimp only [K]; omega
  · intro acc bound v hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
    exact max_le bound (wq_le_twice (scoreCap_zero B z wb hm (by have := zs z hz; omega)))

theorem signed_widths {d S} (L : List (Coeff d)) (small : ∀ z∈L,zwidth z≤S) :
    ∀ z∈Filter.signedList L, zwidth z≤S := by
  intro z hz
  obtain ⟨v,hv,member⟩ := List.mem_flatMap.mp hz
  rcases (by simpa using member : z=v ∨ z= -v) with rfl|rfl
  · exact small _ hv
  · simpa [zwidth] using small v hv

theorem entries_bills {S a b n f} (aw : a.size≤S) (len : n.size≤S) (fee : f≤arithmeticFee (3*S)) (h : b≤n*f) :
    (a+b).size ≤ 32*(S+8) := by
  have x := (Nat.size_le_size h).trans (Encoding.natSize_mul_le n f)
  have y := (Nat.size_le_size fee).trans (arithmeticFee_size _)
  have k := nat_size_add a b
  omega

theorem recordWords_le {m d S} (q : ℚ) (old j : ℕ) (w : Rational.Width q (scoreCap m d S))
    (ow : old≤2*scoreCap m d S) (jw : j.size≤S) : recordWords q old j ≤ slotCap m d S := by
  let K := scoreCap m d S
  have W : 1≤2*K+S+2 := by omega
  have f := scalar_image_width UniformPrepared.bumpTail (UniformPrepared.bumpArgs q old j) W (by
    simp only [UniformPrepared.bumpArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Nat.zero_le _, W,
      (UniformVEnumIn.size_le_self _).trans (w.num.trans (by change scoreCap m d S ≤ 2*K+S+2; dsimp [K]; omega)),
      (UniformVEnumIn.size_le_self _).trans (w.den.trans (by dsimp [K]; omega)),
      (UniformVEnumIn.size_le_self old).trans (ow.trans (by dsimp [K]; omega)), jw.trans (by omega)⟩)
  change _ ≤ max (2*K+S+2+1+1+1) (2*K+S+2+1+1)+1 at f
  have := wq_le_twice w
  change max (max 2 _) (scalarTrace _ _).2.width ≤ 1024*(K+S+8)
  dsimp only [K] at *; omega

theorem makeWords_le {m d S} (B : Mat m d) (z : Coeff d) (minus : Bool) (j ops pk old : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (wz : zwidth z≤S) (jw : j.size≤S)
    (ow : ops.size≤32*(S+8)) (pw : pk.size≤32*(S+8)) (kw : old≤2*scoreCap m d S) :
    makeWords B z minus j ops pk old ≤ slotCap m d S := by
  let v := Filter.oriented minus z
  have wv : zwidth v≤S := by cases minus <;> simpa [v,Filter.oriented,zwidth] using wz
  have recW := recordWords_le (C5.score B 0 v) old j (scoreCap_zero B v wb hm (by omega)) kw jw
  have fee := (UniformVEnumIn.size_le_self (width B+zwidth v)).trans (by omega : width B+zwidth v≤2*S)
  have bill := billBudget_width_le (width B+zwidth v) ops pk (W:=32*(S+8)) (by omega) (by omega) ow pw
  have coeff := scoreCap_coeff (m:=m) (S:=S) v (by omega)
  have org := scoreCap_origin (m:=m) (d:=d) (S:=S) (W:=width B+zwidth v) (by omega)
  change max (max (zwidth z) (priceWords v (width B) ops pk)) (max (originWords m d (width B+zwidth v))
    (recordWords (C5.score B 0 v) old j)) ≤ _
  dsimp only [priceWords,slotCap] at *
  omega

theorem sortChargeWords_le {m d S} (n b ops : ℕ) (nw : n.size≤S) (dw : d≤S) (bw : b≤2*scoreCap m d S)
    (ow : ops.size≤32*(S+8)) : sortChargeWords n d b ops ≤ slotCap m d S := by
  let K := scoreCap m d S
  have small := scoreCap_small m d S
  have L : 1≤2*K := by dsimp [K]; omega
  have f := scalar_image_width (Layered.block UniformPrepared.sortOps) (UniformPrepared.sortArgs n d b ops) L (by
    intro rz hz
    simp only [UniformPrepared.sortArgs,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact L
    · change 2≤_; dsimp [K]; omega
    · exact (UniformVEnumIn.size_le_self _).trans (nw.trans (by dsimp [K]; omega))
    · exact (UniformVEnumIn.size_le_self _).trans (dw.trans (by dsimp [K]; omega))
    · exact nw.trans (by dsimp [K]; omega)
    · exact (UniformVEnumIn.size_le_self _).trans bw
    · exact ow.trans (by dsimp [K]; omega))
  change _ ≤ 2*(2*max (2*(2*(2*(2*(2*K+1+1)+1+1)))) (bits (64:ℤ)))+1 at f
  have lit : bits (64:ℤ)=7 := rfl
  change max (max 2 n.size) (scalarTrace _ _).2.width ≤ 1024*(K+S+8)
  dsimp only [K] at *; omega

theorem keysWords_le {m d S} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (zs : ∀ z∈L,zwidth z≤S) (len : (2*L.length+1).size≤S)
    (ow : ops.size≤S) (pw : pk.size≤S) : keysWords B L ops pk ≤ slotCap m d S := by
  have sizeL : L.length.size≤S := (Nat.size_le_size (by omega : L.length≤2*L.length+1)).trans len
  apply max_le
  · unfold slotCap; omega
  · apply Finset.sup_le
    rintro ⟨j,b⟩ _
    let xs := UniformPrepared.beforeKey L j b
    have pre := signed_widths (L.take j.val) (fun v hv => zs v (List.mem_of_mem_take hv))
    have sz : xs.length≤2*L.length+1 := by
      have := List.length_take_le j.val L
      cases b <;> simp [xs,UniformPrepared.beforeKey,Filter.signed_length] <;> omega
    have small : ∀ v∈xs,zwidth v≤S := by
      intro v hv
      cases b with
      | false => exact pre v hv
      | true =>
        rcases List.mem_append.mp hv with h|h
        · exact pre v h
        · obtain rfl : v=L[j] := List.mem_singleton.mp h
          exact zs _ (List.getElem_mem j.isLt)
    obtain ⟨raw,pkW,kW⟩ := keyStats B xs wb hm small
    have nw := (Nat.size_le_size sz).trans len
    have o := entries_bills ow nw (by (unfold arithmeticFee; gcongr <;> omega)) raw
    have p := nat_size_max pk (Filter.peakWidth B xs)
    have peak := (UniformVEnumIn.size_le_self _).trans pkW
    exact makeWords_le B L[j] b xs.length _ _ _ wb hm (zs _ (List.getElem_mem j.isLt)) nw o (by (rw [p]; omega)) kW

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
