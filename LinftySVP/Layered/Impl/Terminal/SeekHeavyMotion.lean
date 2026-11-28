import LinftySVP.Layered.Impl.Terminal.SeekMotion

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Search Heavy.Builder
open private Machine.heavyRow from LinftySVP.Layered.Impl.Terminal.Next

theorem heavy_row_step {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (heavy : d.light=false) (hi : i < d.lefts.length) (bound : k ≤ d.maxRank)
    (current : m 154=(d.lefts[i].val : ℤ)) (class_ : m 157=((d.leftMask d.lefts[i]).val : ℤ)) :
    ∃ u t, Steps w Machine.heavyRow m u t ∧ t ≤ 12*n+57 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Motion d i k u ∧ Action d i k u := by
  let l := d.lefts[i]
  let x := d.leftMask l
  let q := upperClass x
  let tree := buildPackedRecordQueryTree (records d.rightMask d.rights)
  let rs := tree.query q
  have roots := page.built heavy
  have same : Heavy.TableSame (arena d.tables) m m := fun _ _ _ => rfl
  have fields : Fields d.tables m := ⟨c.restored,page.slots⟩
  have b := d.bounds; have lo := d.tables.low; have before := b.lower
  have streamFit := b.records; have mask := b.masks; have top := b.both
  have kmax : k ≤ R := by simpa only [maxRank,heavy,Bool.false_eq_true,if_false] using bound
  have divide : d.divide=d.first+d.lefts.length := rfl
  have stop_ : d.stop=d.divide+d.rights.length := rfl
  have bit : d.bit=0 := by simp [GroupView.bit,heavy]
  have pos (j : ℕ) : d.position j=j := by simp only [position,bit,Nat.mul_zero,Nat.zero_add]
  have rank : m 141=(k : ℤ) := by simpa only [pos] using c.position
  have roomL := d.left_word l
  have size : rs.length ≤ R := by
    have cert := (query_nodup (records d.rightMask d.rights) q (ids_nodup d.rightMask d.rightUnique)).length_le_card
    simpa only [rs,tree,packedQuery_eq_query,Fintype.card_fin] using cert
  by_cases live : k < rs.length
  · obtain ⟨u,t,run,fee,f,addr⟩ := heavy_found d.tables d.rightMask d.rightUnique d.dimension roots same fields x l.val k d.lhs d.rhs
      d.stride class_ current rank page.lhs page.rhs page.stride roomL.1 (by omega) d.strideFit roomL.2 d.rightRoom live
    have frame := f.mono (includes d.tables.spill).2.2.2.2.1
    have old (j : ℕ) (off : j=24 ∨ j=25) := f (d.tables.spill+j) (by
      simp [heavyWrites,heavyProbeRegs,rankRegs,Heavy.scratch,pendingWrites,pendingRegs,show ctl=256 by rfl]; omega)
    let r := rs[k]
    have ticket : Ticket d i k u := ⟨⟨l,r,addr⟩,(old 24 (Or.inl rfl)).trans c.savedRow,(old 25 (Or.inr rfl)).trans c.savedPosition⟩
    have right : d.rightAt l k = some r := by
      simpa only [rightAt,heavy,Bool.false_eq_true,if_false] using (List.getElem?_eq_getElem live : rs[k]?=some r)
    have bound' : k+1 ≤ d.maxRank := by simpa [maxRank,heavy] using (Nat.succ_le_of_lt (live.trans_le size))
    exact ⟨u,t,run,fee,frame,.hit ticket hi r right (by simp [accepts,heavy]) addr bound',
      .found ticket hi r right addr bound'⟩
  · have C := b.count
    rw [Nat.add_mul,Nat.one_mul] at C
    have off := d.storage.offsetEnd; have idBase := d.tables.idSpace
    have links := d.tables.linkEnd
    have wlen := b.width
    have cn : n ≤ w.hi := by have a := d.tables.room.2.2.2.2; rw [d.dimension] at a; exact a
    have qr := q.code.isLt
    have qv : q.code.val=2^n-1-x.val := upper_code x
    rw [qv] at qr
    have get := (roots m same q).2
    change m (d.tables.counts+n*2^n+q.code.val)=(rs.length : ℤ) at get
    rw [qv,Nat.add_assoc] at get
    have keep (slot v : ℕ) (mem : (slot,v) ∈ d.tables.bindings) := page.slots _ mem
    have p : m (d.tables.spill+9)=((2^n : ℕ):ℤ) := keep 9 _ (by simp [Page.bindings])
    have dim : m (d.tables.spill+37)=(n : ℤ) := (keep 37 _ (by simp [Page.bindings])).trans (congrArg Nat.cast d.dimension)
    have ptr : m (d.tables.spill+16)=d.tables.counts := keep 16 _ (by simp [Page.bindings])
    obtain ⟨u,run,f,addr⟩ := heavy_exhausted (w := w) d.tables.spill n (2^n) x.val d.tables.counts (d.first+i) d.divide k rs.length
      c.restored.spill c.restored.one class_ rank p dim ptr c.row c.divide (c.mode.trans (congrArg Nat.cast bit))
      lo (by omega) x.isLt (by omega) cn (by omega) (by omega) (by omega) get (by omega) (by omega)
    have frame := f.mono (includes d.tables.spill).2.2.2.2.2.1
    have still := (f 178 (by simp [rowEndWrites,heavyProbeRegs,advanceWrites,show ctl=256 by rfl]; omega)).trans c.live
    have cursor := c.follow frame (by simpa only [pos,Nat.add_assoc] using addr) still
    have exhausted : (d.candidates l).length ≤ k := by
      simpa only [candidates,heavy,Bool.false_eq_true,if_false,rs,tree,q,x,l] using Nat.le_of_not_gt live
    exact ⟨u,27,run,by omega,frame,.next hi bound exhausted cursor,.advance cursor⟩

theorem heavy_motion {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (heavy : d.light=false) (hi : i < d.lefts.length) (bound : k ≤ d.maxRank)
    (current : m 154=(d.lefts[i].val : ℤ)) (class_ : m 157=((d.leftMask d.lefts[i]).val : ℤ)) :
    ∃ u t, Steps w Machine.heavyRow m u t ∧ t ≤ 12*n+57 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Motion d i k u := by
  obtain ⟨u,t,run,cost,frame,motion,_⟩ := heavy_row_step d page c heavy hi bound current class_
  exact ⟨u,t,run,cost,frame,motion⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
