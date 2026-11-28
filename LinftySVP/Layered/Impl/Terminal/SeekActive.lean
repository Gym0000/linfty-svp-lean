import LinftySVP.Layered.Impl.Terminal.SeekLightMotion
import LinftySVP.Layered.Impl.Terminal.SeekHeavyMotion
import LinftySVP.Layered.Impl.Terminal.SeekTransfer

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination
open private Machine.lightRow Machine.heavyRow from LinftySVP.Layered.Impl.Terminal.Next

theorem light_action {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (light : d.light=true) (hi : i < d.lefts.length) (bound : k ≤ d.maxRank)
    (current : m 154=(d.lefts[i].val : ℤ)) (class_ : m 157=((d.leftMask d.lefts[i]).val : ℤ)) :
    ∃ u t, Steps w Machine.lightRow m u t ∧ t ≤ 10*n+43 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Action d i k u := by
  obtain ⟨u,t,run,cost,frame,_,act⟩ := light_row_step d page c light hi bound current class_
  exact ⟨u,t,run,cost,frame,act⟩

theorem heavy_action {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (heavy : d.light=false) (hi : i < d.lefts.length) (bound : k ≤ d.maxRank)
    (current : m 154=(d.lefts[i].val : ℤ)) (class_ : m 157=((d.leftMask d.lefts[i]).val : ℤ)) :
    ∃ u t, Steps w Machine.heavyRow m u t ∧ t ≤ 12*n+57 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Action d i k u := by
  obtain ⟨u,t,run,cost,frame,_,act⟩ := heavy_row_step d page c heavy hi bound current class_
  exact ⟨u,t,run,cost,frame,act⟩

theorem active_body {w : Window} {n L R : ℕ} (d : GroupView w n L R) {i k : ℕ} {m : Memory}
    (page : Heap d m) (c : Cursor d i k m) (hi : i < d.lefts.length) (km : k ≤ d.maxRank) :
    ∃ u t, Steps w NoPairs.stepBody m u t ∧ t ≤ 12*n+70 ∧ SameOutside (scanWrites d.tables.spill) m u ∧ Action d i k u := by
  let l := d.lefts[i]
  let x := d.leftMask l
  let t := m.update 153 ((d.divide : ℤ)-(d.first+i : ℕ))
  have b := d.bounds
  have lo := d.tables.low; have before := b.lower; have recs := b.records; have bms := b.masks; have top := b.both
  have leftEnd : d.divide=d.first+d.lefts.length := rfl
  have groupEnd : d.stop=d.divide+d.rights.length := rfl
  have limit : d.divide ≤ w.hi := by omega
  have topReg : ctl < w.hi := by change 256 < w.hi; omega
  have lw : addressBits d.divide ≤ (w.env 0).width := Merge.Rank.address_word w limit
  have iw : addressBits (d.first+i) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have sumWord : bits ((d.first : ℤ)+i) ≤ (w.env 0).width := by rw [← Nat.cast_add]; exact Merge.Rank.address_word w (by omega)
  have test : Steps w (.atom (.sub 153 151 140)) m t 1 := by
    simpa [t,Named.Op.lower,bank,Op.eval,c.divide,c.row] using Steps.atom (w := w) (m := m) (.sub (153 : Fin 256) 151 140)
      (by intro d bad; cases bad) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,c.divide,c.row,lw,iw,sumWord]; omega)
  have f : SameOutside {153} m t := (SameOutside.refl _ _).update (a := 153) (by simp) _
  have on : 0 < t 153 := by simp [t,leftEnd]; omega
  have tw : bits (t 153) ≤ (w.env 0).width := by
    rw [show t 153=((d.divide-(d.first+i) : ℕ):ℤ) by simp [t,Nat.cast_sub (show d.first+i ≤ d.divide by omega)]]
    exact Merge.Rank.address_word w (by omega)
  have idx : l.val < L := l.isLt
  have read := page.ids ⟨i,hi⟩
  have value := page.masks l
  obtain ⟨load,g,id,mask⟩ := read_left (w := w) ((f 146 (by decide)).trans c.records) ((f 147 (by decide)).trans c.masks)
    ((f 140 (by decide)).trans c.row) ((f 241 (by decide)).trans c.restored.one) ((f 242 (by decide)).trans c.restored.two)
    (by omega) (by omega) (by omega) (by have := x.isLt; have := b.width; omega)
    ((f _ (by simp; omega)).trans read) ((f _ (by simp; omega)).trans value)
  let y := evalBlock NoPairs.leftOps t
  have original := f.union_trans g
  have frame : SameOutside (scanWrites d.tables.spill) m y := original.mono (Finset.union_subset (includes _).1 (includes _).2.1)
  have addr := c.advanced
  have same (j : ℕ) (at_ : j=140 ∨ j=141 ∨ j=d.tables.spill+24 ∨ j=d.tables.spill+25) := original j (by simp [leftRegs]; omega)
  have next := c.follow frame (Advanced.keep addr (fun j a => same j (by simpa only [Finset.mem_insert,Finset.mem_singleton] using a)))
    ((original 178 (by decide)).trans c.live)
  have work : ∃ u k', Steps w (.ifPos 145 Machine.lightRow Machine.heavyRow) y u k' ∧ k' ≤ 12*n+60 ∧
      SameOutside (scanWrites d.tables.spill) y u ∧ Action d i k u := by
    cases eqn : d.light with
    | true =>
      obtain ⟨u,k',run,fee,h,out⟩ := light_action d (page.framed frame) next eqn hi km id mask
      have one : y 145=1 := by simpa only [bit,eqn,if_true,Nat.cast_one] using next.mode
      exact ⟨u,_,Steps.ifTrue (r := (145 : Fin 256)) (by change 0 < y 145; omega) topReg
        (one ▸ Merge.Rank.address_word w (by omega : 1 ≤ w.hi)) run,by omega,h,out⟩
    | false =>
      obtain ⟨u,k',run,fee,h,out⟩ := heavy_action d (page.framed frame) next eqn hi km id mask
      have zero : y 145=0 := by simpa only [bit,eqn,Bool.false_eq_true,if_false,Nat.cast_zero] using next.mode
      exact ⟨_,_,Steps.ifFalse (r := (145 : Fin 256)) (by change ¬0 < y 145; omega) topReg
        (show bits (y 145) ≤ _ from zero ▸ Nat.zero_le _) run,by omega,h.update (includes _).2.2.2.2.2.2 1,out.control⟩
  obtain ⟨u,j,choose,fee,h,out⟩ := work
  have live := Steps.ifTrue (r := (153 : Fin 256)) (b := .seq (Machine.set 178 0) Machine.beginGroup) on topReg tw
    (load.seq (choose.seq (Steps.skip w u)))
  exact ⟨u,_,test.seq (live.seq (Steps.skip w u)),by omega,frame.trans h,out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
