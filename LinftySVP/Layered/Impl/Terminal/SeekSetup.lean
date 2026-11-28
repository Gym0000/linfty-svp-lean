import LinftySVP.Layered.Impl.Terminal.SeekEntry
import LinftySVP.Layered.Impl.Terminal.LightProbe

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Heavy.Builder

variable {w : Window} {n L R : ℕ}
theorem start_positions {d : GroupView w n L R} {m : Memory} (v : Heap d m) (r : Bootstrap.Restored d.tables.spill m) :
    ∃ u, RawPath Machine.startRows m u 16 ∧ SameOutside (NoPairs.setupWrites d.tables.spill) m u ∧
      u (d.tables.spill+24)=d.first ∧ u (d.tables.spill+25)=(d.position 0 : ℤ) := by
  let s := d.tables.spill
  have low : 257 < s := d.tables.low
  obtain ⟨f,first⟩ := raw_loadSlot 140 21 s m r.spill low
  let t := evalBlock (Machine.loadSlot 140 21) m
  obtain ⟨g,cur⟩ := raw_saveSlot 140 24 s t ((f 244 (by decide)).trans r.spill) low (by decide)
  let a := evalBlock (Machine.saveSlot 24 140) t
  have fg := f.union_trans g
  have valid : ∀ e ∈ NoPairs.startLoads, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e he; simp [NoPairs.startLoads] at he; rcases he with rfl|rfl <;> decide
  obtain ⟨h,get⟩ := loaded NoPairs.startLoads a ((fg 244 (by simp; omega)).trans r.spill) low valid (by decide)
  let y := evalBlock (loads NoPairs.startLoads) a
  have cut : m (s+22)=(d.divide : ℤ) := v.slots (22,d.divide) (by simp [Page.bindings,divide])
  have l : y 151=(d.divide : ℤ) := (get (151,22) (by decide)).trans ((fg _ (by simp; omega)).trans cut)
  have bit : y 145=(d.bit : ℤ) := (get (145,26) (by decide)).trans ((fg _ (by simp; omega)).trans v.style)
  let mul : Ops := [.mul 141 151 145]
  let z := evalBlock mul y
  have u := block_frame (D := {141}) mul y (by decide)
  have all := (fg.union_trans h).union_trans u
  obtain ⟨k,last⟩ := raw_saveSlot 141 25 s z ((all 244 (by simp [loadWrites,NoPairs.startLoads,loadReg]; omega)).trans r.spill) low (by decide)
  change ∃ a, RawPath (block NoPairs.setupRows) m a 16 ∧ _
  refine ⟨_,raw_block _ _ (by decide),?_,?_,?_⟩ <;> rw [NoPairs.setupRows,Merge.Signed.eval_append,Merge.Signed.eval_append,
    Merge.Signed.eval_append,Merge.Signed.eval_append]
  · exact (all.union_trans k).mono (by intro j hj; simp [NoPairs.setupWrites,loadWrites,NoPairs.startLoads,loadReg] at hj ⊢; tauto)
  · exact (((h.union_trans u).union_trans k) _ (by simp [loadWrites,NoPairs.startLoads,loadReg]; omega)).trans
      (cur.trans (first.trans v.start))
  · exact last.trans (by simp [z,position,mul,evalBlock,Named.Op.lower,bank,Op.eval,l,bit])

def resumeOps := Machine.loadSlot 141 Machine.Slot.position++[.add 141 141 Machine.one]++Machine.saveSlot Machine.Slot.position 141

theorem resume_positions {d : GroupView w n L R} {m : Memory} {i k : ℕ} (r : Bootstrap.Restored d.tables.spill m)
    (ix : i ≤ d.lefts.length) (bound : k+1 ≤ d.maxRank) (read : m (d.tables.spill+25)=(d.position k : ℤ)) :
    let u := evalBlock resumeOps m
    Steps w (block resumeOps) m u 7 ∧ SameOutside (skipWrites d.tables.spill) m u ∧ u (d.tables.spill+25)=(d.position (k+1) : ℤ) := by
  have lo := d.tables.low; have area := d.tables.room.1
  have p := positions d i (k+1) ix bound
  have next : d.position (k+1)=d.position k+1 := by simp only [position,Nat.add_assoc]
  have cap : d.position k+1 ≤ w.hi := next ▸ p.2.1
  obtain ⟨load,f,pos⟩ := DirectoryBank.load (w := w) 141 r.spill read lo (by omega) (Merge.Rank.address_word w (by omega))
  obtain ⟨skip,g,_,saved⟩ := skip_right (w := w) ((f 244 (by decide)).trans r.spill) ((f 241 (by decide)).trans r.one) pos lo (by omega) cap
  have text : resumeOps=Machine.loadSlot 141 25++skipOps := by simp only [resumeOps,skipOps,List.append_assoc,Machine.Slot.position]
  rw [text,Merge.Signed.eval_append]
  exact ⟨Merge.Sequence.blocks _ _ load skip,(f.mono (by intro j hj; simp [skipWrites] at hj ⊢; tauto)).trans g,next.symm ▸ saved⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
