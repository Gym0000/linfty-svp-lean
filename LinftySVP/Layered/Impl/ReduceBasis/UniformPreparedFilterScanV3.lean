import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterTest
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterComposition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Filter (deltaAt auxAt keysAt afterKeys endAt scanWrites scanHeap scanRegs testRegs testWrites testKey segment segment_eval
  segment_next inOrder tags Tag refs refs_length sorted_keys sorted_values scan_spec key_nonnegative accept_size acceptKey keyed)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private def orderedValues {m d} (B : Mat m d) (S : List (Coeff d)) :=
  (S.map (keyed B)).mergeSort Filter.order

private def scanPrefix {m d} (B : Mat m d) (S : List (Coeff d)) (ops pk j : ℕ) :=
  let out := ((orderedValues B S).take j).foldlM (acceptKey B) []
  (⟨out.out,ops+out.localOps,out.calls,max pk out.peak⟩ : Run (List (Coeff d)))

private def scanKey {m d} (B : Mat m d) (S : List (Coeff d)) (i : ℕ) : Filter.Scored d :=
  ((orderedValues B S)[i]?).getD (0,0)

noncomputable def scanFee {m d} (B : Mat m d) (S : List (Coeff d)) (ops pk : ℕ) :=
  (Finset.range S.length).sup (fun i => testSteps B (scanPrefix B S ops pk i).out (scanKey B S i))

noncomputable def scanWords {m d} (B : Mat m d) (S : List (Coeff d)) (ops pk : ℕ) :=
  max (max 1 S.length.size) ((Finset.range S.length).sup (fun i =>
    let st := scanPrefix B S ops pk i
    testWords B st.out (scanKey B S i) st.localOps st.peak))

noncomputable def scanBudget {m d} (B : Mat m d) (S : List (Coeff d)) (ops pk T : ℕ) : Budget :=
  ⟨SlideMeasure.cost S.length (scanFee B S ops pk),T,scanWords B S ops pk+T.size⟩

private theorem prefixEq {m d} (B : Mat m d) (S : List (Coeff d)) (a ops pk j : ℕ) :
    segment B (inOrder B a S) ops pk j=scanPrefix B S ops pk j := by
  rw [segment_eval]
  simp only [List.map_take,sorted_values,scanPrefix,orderedValues]

theorem filterScanIn {m d p s a T : ℕ} (B : Mat m d) (S : List (Coeff d)) (ops pk : ℕ)
    (hm : m≤T) (hd : d≤T) (hs : s≤T) (endFits : endAt a d S.length≤T) :
    FilterScanResource B S p s a ops pk (scanBudget B S ops pk T) := by
  intro kp left right
  refine ⟨scanWrites a d S.length,?_⟩
  rintro w fit v ⟨mat,before,hi,lit,signed,sorted,len,keys,diffP,acceptedP,count,wbV,cash⟩
  let X := scanWords B S ops pk+T.size
  let ts := inOrder B a S
  let n := S.length
  let dp := deltaAt a d n
  let floor := afterKeys a d n
  let top := endAt a d n
  let D := scanWrites a d n
  let W := testRegs∪scanHeap a d n
  let A := segment B ts ops pk
  change dp+d≤kp at left
  change kp+3*n≤floor at right
  have card : ts.length=n := by simp [ts,inOrder,tags,n]
  have topEq : top=floor+n*d := rfl
  have dpEq : dp=a+n*d := rfl
  let I (i : ℕ) (u : Memory) := SameOutside D v u ∧ ∃ bp : ℕ, floor≤bp ∧ bp+(A i).out.length*d=top ∧
    u Filter.accepted.val=(bp : ℤ) ∧ u Filter.number.val=((A i).out.length : ℤ) ∧ Packed u bp (A i).out ∧ Ledger u (A i).localOps (A i).peak
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (i : ℕ) {u w : Memory} (fr : SameOutside (cursors 228 229) u w) (h : I i u) : I i w := by
    obtain ⟨vu,bp,low,room,pointer,ct,buff,paid⟩ := h
    exact ⟨vu.trans (fr.mono ctr),bp,low,room,(fr _ (by decide)).trans pointer,(fr _ (by decide)).trans ct,buff.keep fr (by
      intro j hit; have := (Finset.mem_Ico.mp hit).1; simp [cursors,show ctl=256 from rfl]; omega),paid.keep fr (by decide) (by decide)⟩

  have nT : n≤T := by dsimp [endAt,afterKeys,Filter.auxAt,Filter.keysAt,deltaAt] at endFits; dsimp [n]; omega
  have topT : top≤T := endFits
  have step (i : Fin ts.length) : FragmentIn testKey W
      (fun u => I i.val u ∧ u 228=(i.val:ℤ) ∧ u 229=((ts.length-i.val:ℕ):ℤ) ∧ u 45=1) (I (i.val+1))
      ⟨scanFee B S ops pk,T,X⟩ := by
    rintro win wf u ⟨h,ix,_,_⟩
    obtain ⟨vu,bp,low,room,ptr,ct,heap,paid⟩ := h
    have iFit : i.val<n := card ▸ i.isLt
    have cap : (A i.val).out.length≤ i.val := by
      dsimp only [A]; rw [segment_eval]
      simpa [Nat.min_eq_left (Nat.le_of_lt i.isLt)] using ((scan_spec B ((ts.take i.val).map Tag.value) []).2)
    have avail := Nat.mul_le_mul_right d (show (A i.val).out.length+1≤n by omega)
    rw [Nat.succ_mul] at avail
    have safereg (r : R) (free : r.val∉scanRegs) := vu r.val (Finset.notMem_union.mpr ⟨free,fun hit => by
      rcases Finset.mem_union.mp hit with x|x <;> have lo := (Finset.mem_Ico.mp x).1 <;> have := r.isLt <;>
        first | change dp≤_ at lo; omega | change floor≤_ at lo; omega⟩)
    have keep (j : ℕ) (hj : 257 < j) (zone : j<dp ∨ dp+d≤j ∧ j<floor) : j∉D := by
      apply Finset.notMem_union.mpr
      exact ⟨fun x => by have := (Finset.mem_Ico.mp ((show scanRegs⊆Face.bankArea by decide) x)).2; omega,
        Finset.notMem_union.mpr ⟨fun x => by obtain ⟨lo,up⟩ := Finset.mem_Ico.mp x; change dp≤j at lo; change j<dp+d at up; omega,
          fun x => by have lo := (Finset.mem_Ico.mp x).1; change floor≤j at lo; omega⟩⟩
    have matU := Height.keep_basis_below mat before hi vu (by decide) (by decide) (by intro j hit; rcases Finset.mem_union.mp hit with x|x <;>
      have lo := (Finset.mem_Ico.mp x).1 <;> first | change dp≤j at lo; omega | change floor≤j at lo; omega)
    have sU := signed.keep vu (by intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact keep j (by omega) (Or.inl up))
    have buf := sorted.keep vu (by
      intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; simp only [List.length_mergeSort,refs_length] at up
      exact keep j (by omega) (Or.inr ⟨by omega,by omega⟩))
    let tag := ts[i]
    obtain ⟨lb,ub,eq,z⟩ := tag.read B S sU (List.getElem_mem i.isLt)
    rw [← (sorted_keys B a S)] at buf
    have keyI : Sort.Record u (Sort.atRecord kp i.val) tag.key := by simpa [tag] using buf (⟨i.val,by simp⟩ : Fin (ts.map Tag.key).length)
    have lits : Literals u := ⟨(safereg 44 (by decide)).trans lit.1,(safereg 45 (by decide)).trans lit.2.1,(safereg 46 (by decide)).trans lit.2.2⟩

    have actualState : A i.val=scanPrefix B S ops pk i.val := prefixEq B S a ops pk i.val
    have actualKey : scanKey B S i.val=tag.value := by
      change (((S.map (keyed B)).mergeSort Filter.order)[i.val]?).getD _=tag.value
      rw [←sorted_values B a S]
      simp [ts,tag,List.getElem?_eq_getElem (by simpa [ts] using i.isLt : i.val<((inOrder B a S).map Tag.value).length)]
    have sup (f : ℕ → ℕ) : f i.val ≤ (Finset.range S.length).sup f :=
      Finset.le_sup (Finset.mem_range.mpr iFit)
    have word : testWords B (A i.val).out tag.value (A i.val).localOps (A i.val).peak≤X := by
      rw [actualState,←actualKey]
      exact (sup _).trans ((le_max_right ..).trans (Nat.le_add_right .. : scanWords B S ops pk≤X))
    obtain ⟨b,k,test,kf,ubFr,nxt,origin,bptr,nR,pack,bill⟩ := testKeyIn B (A i.val).out tag _ _
      (fun x y => (before x y).trans_le (by omega : a≤dp)) (by omega) (by omega : 257<kp) (by omega : 257<tag.ptr) ub
      (by omega : dp+d+d≤bp) (eq ▸ key_nonnegative B tag.coeff) (by change kp+3*i.val+3≤T; omega)
      (room.trans_le topT) hm hd hs (cap.trans (iFit.le.trans nT)) (Nat.le_add_left ..) word win wf u
      ⟨matU,lits,ptr,ct,(safereg Sort.src (by decide)).trans keys,ix,keyI,(safereg Filter.diff (by decide)).trans diffP,z,heap,
        (safereg wb (by decide)).trans wbV,paid⟩
    have fee : k ≤ scanFee B S ops pk := by
      refine le_trans ?_ (sup (fun j => testSteps B (scanPrefix B S ops pk j).out (scanKey B S j)))
      simpa only [←actualState,actualKey] using kf
    have sub : testWrites dp bp d⊆W := Finset.union_subset_union (by rfl) (Finset.union_subset_union (by rfl) (by
      intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact Finset.mem_Ico.mpr ⟨by change floor≤j; omega,by change j<top; omega⟩))
    have fits := Nat.mul_le_mul_right d (accept_size B (A i.val).out tag.value)
    rw [Nat.add_mul,Nat.one_mul] at fits
    have nlow : floor≤nxt := by omega
    refine ⟨_,_,test,fee,ubFr.mono sub,vu.trans (ubFr.mono (sub.trans (Finset.union_subset_union Finset.subset_union_right (by rfl)))),nxt,nlow,?_,bptr,?_,?_,?_⟩ <;>
      simpa only [A,tag,segment_next,Bind.bind] using (by first | exact origin.trans room | exact nR | exact pack | exact bill)
  have init : I 0 v := ⟨SameOutside.refl _ _,top,by omega,by simp [A,Filter.segment],acceptedP,count,fun i => Fin.elim0 i,cash⟩
  have free (r : R) (ok : r.val∉testRegs) : r.val∉W := Finset.notMem_union.mpr ⟨ok,fun hit => by
    have := r.isLt; rcases Finset.mem_union.mp hit with x|x <;> have lo := (Finset.mem_Ico.mp x).1 <;>
      first | change dp≤_ at lo; omega | change floor≤_ at lo; omega⟩

  have cap : 257≤T := by omega
  have width : max 1 ts.length.size≤X := by
    rw [card]
    exact (le_max_left ..).trans (Nat.le_add_right .. : scanWords B S ops pk≤X)
  have loop := FragmentIn.times 228 229 Sort.n testKey ts.length (scanFee B S ops pk) T X I W
    (by decide) (by decide) (by decide) (by decide) (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable cap width step
  obtain ⟨u,k,run,fee,_,state⟩ := loop w fit v ⟨init,by simpa only [card] using len,lit.1,lit.2.1⟩
  exact ⟨u,k,run,by change k ≤ SlideMeasure.cost n _; rw [card] at fee; exact fee,state.1,trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
