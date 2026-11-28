import LinftySVP.Layered.Impl.Terminal.SeekMotion

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination
open private Machine.lightRow from LinftySVP.Layered.Impl.Terminal.Next

theorem light_row_step {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (light : d.light=true) (hi : i < d.lefts.length) (bound : k ≤ d.maxRank)
    (current : m 154=(d.lefts[i].val : ℤ)) (class_ : m 157=((d.leftMask d.lefts[i]).val : ℤ)) :
    ∃ u t, Steps w Machine.lightRow m u t ∧ t ≤ 10*n+43 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Motion d i k u ∧ Action d i k u := by
  let s := d.tables.spill
  let l := d.lefts[i]
  let x := d.leftMask l
  have low : 257 < s := d.tables.low
  have b := d.bounds
  have lo : s+44 ≤ d.storage.records := b.lower
  have streamFit := b.records; have masks := b.masks; have top := b.both
  have kmax : k ≤ d.rights.length := by simpa only [maxRank,light,if_true] using bound
  have cut : d.divide=d.first+d.lefts.length := rfl
  have stop_ : d.stop=d.divide+d.rights.length := rfl
  have bit : d.bit=1 := by simp [GroupView.bit,light]
  have pos (j : ℕ) : d.position j=d.divide+j := by simp only [position,bit,Nat.mul_one]
  have si := d.left_word l
  have rightsCap : R ≤ w.hi := by omega
  by_cases kr : k < d.rights.length
  · let r := d.rights[k]
    let y := d.rightMask r
    have jr := r.isLt
    have ri := d.right_word r
    have id : m (d.storage.records+2*(d.divide+k)+1)=((L+r.val : ℕ):ℤ) := by
      have raw := page.right.ids ⟨k,kr⟩
      simpa only [Stable.recordCell,divide,Nat.mul_comm _ 2,d.leftCount] using raw
    have msk : m (d.storage.masks+(L+r.val))=(y.val : ℤ) := by simpa only [Stable.maskCell,d.leftCount] using page.right.masks r
    have src : Sources s n L (d.divide+k) d.stop d.storage.records d.storage.masks d.lhs d.rhs d.stride l.val x.val m :=
      ⟨c.restored.spill,c.restored.zero,c.restored.one,c.restored.two,current,class_,by simpa only [pos] using c.position,
        c.stop,c.records,c.masks,c.leftCount,c.live,page.lhs,page.rhs,page.stride⟩
    have act : d.divide+k < d.stop := by omega
    have sorted : d.storage.records+2*(d.divide+k)+1 < d.storage.masks := by omega
    have cap : d.storage.masks+(L+r.val) < w.hi := by omega
    by_cases accept : Masks.hits n y.val x.val=0
    · obtain ⟨u,t,run,cost,f,addr⟩ := light_found src act low lo sorted (by omega) cap si.2 ri.2 d.strideFit si.1 ri.1
        b.width x.isLt y.isLt id msk accept
      have old (j : ℕ) (off : j=24 ∨ j=25) := f (s+j) (by
        simp [foundWrites,probeRegs,Light.writes,pendingWrites,pendingRegs,show ctl=256 by rfl]; omega)
      have ticket : Ticket d i k u := ⟨⟨l,r,addr⟩,(old 24 (Or.inl rfl)).trans c.savedRow,(old 25 (Or.inr rfl)).trans c.savedPosition⟩
      have right : d.rightAt l k = some r := by simp [rightAt,light,r,kr]
      have good : d.accepts l r = true := by
        simp only [accepts,light,if_true]
        exact decide_eq_true accept
      have bound' : k+1 ≤ d.maxRank := by simpa [maxRank,light] using kr
      exact ⟨u,t,run,cost,f.mono (includes s).2.2.2.1,
        .hit ticket hi r right good addr bound',.found ticket hi r right addr bound'⟩
    · have flag : 0 < Masks.hits n y.val x.val := Nat.pos_of_ne_zero accept
      obtain ⟨u,t,run,cost,f,out⟩ := light_visit src act low lo sorted (by omega) cap si.2 ri.2 d.strideFit si.1 ri.1
        b.width x.isLt y.isLt id msk
      rw [if_pos flag] at out
      have frame := f.mono (includes s).2.2.1
      have kept (j : ℕ) (h : j=140 ∨ j=s+24) := f j (by
        simp [visitWrites,visitRegs,probeRegs,Light.writes,pendingRegs,show ctl=256 by rfl]; omega)
      have rank : d.position (k+1)=d.divide+k+1 := by rw [pos]; omega
      have next : Advanced s (d.first+i) (d.position (k+1)) u :=
        ⟨(kept 140 (Or.inl rfl)).trans c.row,(kept (s+24) (Or.inr rfl)).trans c.savedRow,rank.symm ▸ out.1,rank.symm ▸ out.2.1⟩
      have cursor := c.follow frame next out.2.2
      exact ⟨u,t,run,cost,frame,.pass light hi kr r (by simp [rightAt,light,r,kr])
        (by simp only [accepts,light,if_true]; exact decide_eq_false accept) cursor,.skip light kr cursor⟩
  · have equality : d.position k=d.stop := by rw [pos]; omega
    have size : d.first+i+1 ≤ w.hi := by omega
    obtain ⟨u,run,f,addr⟩ := light_exhausted (w := w) c.restored.spill c.restored.one c.row c.divide (c.mode.trans (congrArg Nat.cast bit))
      c.stop c.position equality.ge low (by omega) size (by omega) (by omega)
    have frame := f.mono (includes s).2.2.2.2.2.1
    have live := (f 178 (by simp [rowEndWrites,heavyProbeRegs,advanceWrites,show ctl=256 by rfl]; omega)).trans c.live
    have next : Advanced s (d.first+(i+1)) (d.position 0) u := by simpa only [pos,Nat.add_zero,Nat.add_assoc] using addr
    have cursor := c.follow frame next live
    exact ⟨u,12,run,by omega,frame,.next hi bound (by simp only [candidates,light,if_true]; omega) cursor,.advance cursor⟩

theorem light_motion {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (light : d.light=true) (hi : i < d.lefts.length) (bound : k ≤ d.maxRank)
    (current : m 154=(d.lefts[i].val : ℤ)) (class_ : m 157=((d.leftMask d.lefts[i]).val : ℤ)) :
    ∃ u t, Steps w Machine.lightRow m u t ∧ t ≤ 10*n+43 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Motion d i k u := by
  obtain ⟨u,t,run,cost,frame,motion,_⟩ := light_row_step d page c light hi bound current class_
  exact ⟨u,t,run,cost,frame,motion⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
