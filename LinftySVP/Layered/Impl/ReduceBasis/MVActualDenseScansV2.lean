import LinftySVP.Layered.Impl.ReduceBasis.MVInactiveVisitsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

noncomputable def pendingVisits {d} (A : Table d) (v : Memory) : ℕ :=
  let a := evalBlock (qset score 0 ++ [.const winner 0,.const index 0]) v
  ∑ i ∈ Finset.range A.size, if tag (A[i]?.join)=2 then Executed.count visit (Executed.visitEntry visit a i) else 0

theorem scan_entries {m d} (B : Mat m d) (t : Point m) (A : Table d) {p s tp base v}
    (src : Prices B t p s tp v) (tableAt : Slots.At A base v) (ptr : v table.val=(base : ℤ))
    (size : v slots.val=(A.size : ℤ)) (ops pk : ℕ) (meter : Ledger v ops pk) :
    let os := qset score 0 ++ [.const winner 0,.const index 0]
    let a := evalBlock os v
    let res := scanned B t A ops pk
    let Inv (k : ℕ) (u : Memory) := SameOutside writes v u ∧ Selected u (res k).out ∧ Ledger u (res k).localOps (res k).peak
    ∃ b, Physical (block os) v a ∧ Physical (times 148 149 slots visit) a b ∧
      (∀ i : Fin A.size, Inv i.val (Executed.visitEntry visit a i.val) ∧
        Executed.visitEntry visit a i.val 148=(i.val : ℤ) ∧
        Executed.visitEntry visit a i.val 149=((A.size-i.val : ℕ) : ℤ)) ∧
      Executed.count (times 148 149 187 visit) a=5+5*A.size+
        ∑ i ∈ Finset.range A.size, Executed.count visit (Executed.visitEntry visit a i) := by
  intro os a res Inv
  have ctr : cursors 148 149⊆writes := by decide
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 148 149) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (fr.mono ctr),selected_keep h.2.1 fr (by decide) (by decide) (by decide) (by decide) (by decide),
      h.2.2.keep fr (by decide) (by decide)⟩
  have step (i : Fin A.size) (a : Memory) (h : Inv i.val a) (ix : a 148=(i.val : ℤ))
      (_ : a 149=((A.size-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ Inv (i.val+1) b := by
    have price := src.keep h.1 (by decide) (by decide)
    have tab := tableAt.keep h.1 (by decide)
    obtain ⟨b,st,fr,ans,paid⟩ := visit_path B t i.val base price tab.above ((h.1 _ (by decide)).trans ptr)
      ix A[i] (tab.entries i) (res i.val) h.2.1 h.2.2
    refine ⟨b,st,fr,h.1.trans (fr.mono visit_sub),?_,?_⟩ <;>
      simpa only [res,next] using (by first | exact ans | exact paid)
  have fr := evalBlock_frame (ops := os) (m := v) (d := ({144,145,146,147} : Finset ℕ)) (by
    simp [os,qset,score,winner,index,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have fa := fr.mono (show ({144,145,146,147} : Finset ℕ)⊆writes by decide)
  have no : a winner.val=0 := by simp [a,os,score,winner,index,qset,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have init : Inv 0 a := ⟨fa,no,meter.keep fr (by decide) (by decide)⟩
  have la := local_literals (fa.mono (show writes⊆locals 256 by decide)) src.literals
  obtain ⟨b,scan,_,_⟩ := times_path 148 149 slots visit A.size Inv visitWrites
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) stable step a init
    ((fa _ (by decide)).trans size) la.1 la.2.1
  have trace := Executed.scan_trace visit A.size Inv visitWrites (by decide) (by decide) (by decide)
    stable (fun i u h j k => step i u h j k ((h.1 45 (by decide)).trans src.literals.2.1)) a init
    ((fa _ (by decide)).trans size) la.1 la.2.1
  exact ⟨b,Physical.blockRun os v (by simp [os,qset,Named.Op.lower]),scan,trace⟩

/-- The residual contains the complete physical visit exactly at pending
keys. The control allowance covers all inactive occurrences and all ticks. -/
theorem scan_count {m d} (B : Mat m d) (t : Point m) (A : Table d) {p s tp base v}
    (src : Prices B t p s tp v) (tableAt : Slots.At A base v) (ptr : v table.val=(base : ℤ))
    (size : v slots.val=(A.size : ℤ)) (ops pk : ℕ) (meter : Ledger v ops pk) :
    Executed.count body v ≤ 9+14*A.size+pendingVisits A v := by
  let os := qset score 0 ++ [.const winner 0,.const index 0]
  let a := evalBlock os v
  obtain ⟨_,start,scan,entries_ok,time⟩ := scan_entries B t A src tableAt ptr size ops pk meter
  let entries := Executed.visitEntry visit a
  have slotBound (i : ℕ) (hi : i∈Finset.range A.size) :
      Executed.count visit (entries i) ≤ 9+
        (if tag A[i]?.join=2 then Executed.count visit (entries i) else 0) := by
    by_cases live : tag A[i]?.join=2
    · simp [live]
    rw [ite_eq_right live,Nat.add_zero]
    let j : Fin A.size := ⟨i,Finset.mem_range.mp hi⟩
    obtain ⟨hold,ix,_⟩ := entries_ok j
    have tableNow := tableAt.keep hold.1 (by decide)
    have header : ScanCharge.Header base d A.size (entries i) :=
      ⟨(hold.1 _ (by decide)).trans ptr,(hold.1 _ (by decide)).trans src.matrix.columns,
        (hold.1 _ (by decide)).trans size,(hold.1 _ (by decide)).trans src.literals.1,
        (hold.1 _ (by decide)).trans src.literals.2.1⟩
    apply (ScanCharge.pop_inactive base d A.size _ tableAt.above header j ix _).le
    rw [slot_tag (tableNow.entries j)]
    have entry : A[i]?.join = A[j] := by
      rw [Array.getElem?_eq_getElem (Finset.mem_range.mp hi),Option.join_some]; rfl
    rw [entry] at live
    rcases val : A[j] with _|⟨z,b⟩
    · norm_num [tag]
    · cases b
      · norm_num [tag]
      · exact (live (val ▸ rfl)).elim
  change Executed.count (.seq (block os) (.seq (times 148 149 slots visit) .skip)) v ≤ _
  rw [Executed.seq start (scan.seq (Physical.skip _)),Executed.seq scan (Physical.skip _),Executed.skip,show slots=(187 : R) from rfl,time,
    Executed.block os v (by simp [os,qset,Named.Op.lower])]
  have all := Finset.sum_le_sum slotBound
  rw [Finset.sum_add_distrib] at all
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at all
  change 4+(5+5*A.size+(∑ i ∈ Finset.range A.size, Executed.count visit (entries i))+0) ≤ _
  change (∑ i ∈ Finset.range A.size, Executed.count visit (entries i)) ≤ A.size*9+pendingVisits A v at all
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

noncomputable def occupiedVisits {d} (A : Table d) (v : Memory) : ℕ :=
  let a := v.update 220 1
  ∑ i ∈ Finset.range A.size, if (A[i]?.join).isSome then Executed.count doneItem (Executed.visitEntry doneItem a i) else 0

theorem scan_entries {m r} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) {tb p s v}
    (mat : BasisAt B p s v) (wB : v wb.val=(width B : ℤ)) (lit : Literals v) (tab : Slots.At A tb v)
    (ptr : v table.val=(tb : ℤ)) (n : v slots.val=(A.size : ℤ)) (bound : Rational.Pair v 218 lo)
    (ops pk : ℕ) (cash : Ledger v ops pk) :
    let a := v.update 220 1
    let S := donePrefix B lo A ops pk
    let Inv (k : ℕ) (u : Memory) := SameOutside doneRegs v u ∧ u finished.val=boolWord (S k).out ∧
      Ledger u (S k).localOps (S k).peak
    ∃ b, Physical (op (.const finished 1)) v a ∧ Physical (times 148 149 slots doneItem) a b ∧
      (∀ i : Fin A.size, Inv i.val (Executed.visitEntry doneItem a i.val) ∧
        Executed.visitEntry doneItem a i.val 148=(i.val : ℤ) ∧
        Executed.visitEntry doneItem a i.val 149=((A.size-i.val : ℕ) : ℤ)) ∧
      Executed.count (times 148 149 187 doneItem) a=5+5*A.size+
        ∑ i ∈ Finset.range A.size, Executed.count doneItem (Executed.visitEntry doneItem a i) := by
  intro a S Inv
  have ctr : cursors 148 149⊆doneRegs := by decide
  have sub : doneStepRegs⊆doneRegs := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (f.mono ctr),(f _ (by decide)).trans h.2.1,h.2.2.keep f (by decide) (by decide)⟩
  have step (i : Fin A.size) (a : Memory) (h : Inv i.val a) (ix : a 148=(i.val : ℤ))
      (_ : a 149=((A.size-i.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical doneItem a b ∧ SameOutside doneStepRegs a b ∧ Inv (i.val+1) b := by
    obtain ⟨b,st,fr,value,paid⟩ := done_item_path B lo A tb p s a i (mat.keepBank h.1 (by decide) (by decide))
      ((h.1 _ (by decide)).trans wB) (local_literals (h.1.mono (by decide : doneRegs⊆locals 256)) lit)
      (tab.keep h.1 (by decide)) ((h.1 _ (by decide)).trans ptr) ix (keepPair h.1 (by decide) (by decide) bound)
      _ _ _ h.2.1 h.2.2
    exact ⟨b,st,fr,h.1.trans (fr.mono sub),by simpa only [S,done_succ,Bind.bind] using value,
      by simpa only [S,done_succ,Bind.bind] using paid⟩
  have fr : SameOutside {220} v a := (SameOutside.refl _ _).update (by decide : 220∈({220} : Finset ℕ)) _
  have ia : Inv 0 a := ⟨fr.mono (by decide),by simp [S,donePrefix,a,finished,boolWord],cash.keep fr (by decide) (by decide)⟩
  obtain ⟨b,loop,_,_⟩ := times_path 148 149 slots doneItem A.size Inv doneStepRegs (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) stable step a ia ((fr _ (by decide)).trans n)
    ((fr _ (by decide : 44∉({220} : Finset ℕ))).trans lit.1) ((fr _ (by decide : 45∉({220} : Finset ℕ))).trans lit.2.1)
  have trace := Executed.scan_trace doneItem A.size Inv doneStepRegs (by decide) (by decide) (by decide)
    stable (fun j u h ix rem => step j u h ix rem ((h.1 45 (by decide)).trans lit.2.1)) a ia
    ((fr _ (by decide)).trans n) ((fr _ (by decide : 44∉({220} : Finset ℕ))).trans lit.1)
    ((fr _ (by decide : 45∉({220} : Finset ℕ))).trans lit.2.1)
  exact ⟨b,Physical.instruction _ _ (by simp [Named.Op.lower]),loop,trace⟩

theorem scan_count {m r} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) {tb p s v}
    (mat : BasisAt B p s v) (wB : v wb.val=(width B : ℤ)) (lit : Literals v) (tab : Slots.At A tb v)
    (ptr : v table.val=(tb : ℤ)) (n : v slots.val=(A.size : ℤ)) (bound : Rational.Pair v 218 lo)
    (ops pk : ℕ) (cash : Ledger v ops pk) :
    Executed.count doneBody v ≤ 6+14*A.size+occupiedVisits A v := by
  let a := v.update 220 1
  obtain ⟨_,init,loop,entries_ok,time⟩ := scan_entries B lo A mat wB lit tab ptr n bound ops pk cash
  let entries := Executed.visitEntry doneItem a
  have slotBound (i : ℕ) (hi : i∈Finset.range A.size) :
      Executed.count doneItem (entries i) ≤ 9+
        (if (A[i]?.join).isSome then Executed.count doneItem (entries i) else 0) := by
    by_cases live : (A[i]?.join).isSome
    · simp [live]
    rw [ite_eq_right live,Nat.add_zero]
    let j : Fin A.size := ⟨i,Finset.mem_range.mp hi⟩
    obtain ⟨hold,ix,_⟩ := entries_ok j
    have hdr : ScanCharge.Header tb (r+1) A.size (entries i) :=
      ⟨(hold.1 _ (by decide)).trans ptr,(hold.1 _ (by decide)).trans mat.columns,(hold.1 _ (by decide)).trans n,
        (hold.1 _ (by decide)).trans lit.1,(hold.1 _ (by decide)).trans lit.2.1⟩
    have empty : A[j]=none := by
      have entry : A[i]?.join = A[j] := by
        rw [Array.getElem?_eq_getElem (Finset.mem_range.mp hi),Option.join_some]; rfl
      simpa only [entry,Option.not_isSome_iff_eq_none] using live
    have tag := Pop.slot_tag ((tab.keep hold.1 (by decide)).entries j)
    rw [empty] at tag
    exact (ScanCharge.done_vacant tb _ _ _ tab.above hdr j ix tag).le
  change Executed.count (.seq _ (.seq _ .skip)) v ≤ _
  rw [Executed.seq init (loop.seq (Physical.skip _)),Executed.seq loop (Physical.skip _),
    Executed.skip,Executed.atom _ v (by simp [Named.Op.lower]),show slots=(187 : R) from rfl,time]
  have all := Finset.sum_le_sum slotBound
  rw [Finset.sum_add_distrib] at all
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at all
  change (∑ i ∈ Finset.range A.size, Executed.count doneItem (entries i)) ≤ A.size*9+occupiedVisits A v at all
  change 1+(5+5*A.size+(∑ i ∈ Finset.range A.size, Executed.count doneItem (entries i))+0) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
