import LinftySVP.Layered.Impl.Terminal.SeekSetup
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Merge

theorem checked_positions {w : Window} {n L R : ℕ} {d : GroupView w n L R} {m : Memory} (h : Heap d m) (r : Bootstrap.Restored d.tables.spill m) :
    ∃ u, Steps w Machine.startRows m u 16 ∧ SameOutside (NoPairs.setupWrites d.tables.spill) m u ∧
      u (d.tables.spill+24)=d.first ∧ u (d.tables.spill+25)=(d.position 0 : ℤ) := by
  let s := d.tables.spill
  have low : 257 < s := d.tables.low
  have room := d.tables.room.1; change s+44 ≤ w.hi at room
  have cap := positions d 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have initial : d.first ≤ w.hi := by simpa using cap.1
  obtain ⟨first,f,cur⟩ := DirectoryBank.load (w := w) 140 r.spill h.start low (by omega) (Rank.address_word w initial)
  let t := evalBlock (Machine.loadSlot 140 21) m
  obtain ⟨save,g,_⟩ := DirectoryBank.save (w := w) (i := 24) 140 (by decide) ((f 244 (by decide)).trans r.spill) cur low
    (by omega) (Rank.address_word w initial)
  let y := evalBlock (Machine.saveSlot 24 140) t
  have fg := f.union_trans g
  have spill : y 244=s := (fg 244 (by simp; omega)).trans r.spill
  have divider : y (s+22)=(d.divide : ℤ) := (fg _ (by simp; omega)).trans (h.slots (22,d.divide) (by simp [Heavy.Builder.Page.bindings,divide]))
  have mode : y (s+26)=(d.bit : ℤ) := (fg _ (by simp; omega)).trans h.style
  have loads := loads_path (w := w) NoPairs.startLoads y spill low (fun e he => by
    simp only [NoPairs.startLoads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl <;> dsimp
    · exact ⟨by decide,by omega,divider ▸ Rank.address_word w cap.2.2.2.1⟩
    · exact ⟨by decide,by omega,mode ▸ Rank.address_word w (by omega : d.bit ≤ w.hi)⟩)
  obtain ⟨q,get⟩ := loaded NoPairs.startLoads y spill low (by intro e he; simp [NoPairs.startLoads] at he; rcases he with rfl|rfl <;> decide) (by decide)
  let v := evalBlock (Termination.loads NoPairs.startLoads) y
  have a : v 151=(d.divide : ℤ) := (get (151,22) (by decide)).trans divider
  have b : v 145=(d.bit : ℤ) := (get (145,26) (by decide)).trans mode
  let mul : Ops := [.mul 141 151 145]
  let tr : List Words.Instruction := [.mul 141 151 145 d.divide d.bit]
  have valid : Words.valid w {141} tr v := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest,a,b]; omega
  obtain ⟨safe,k,replay⟩ := Words.trace (by change 256 < w.hi; omega) valid
  change safeBlock w mul v at safe; change writesIn {141} mul v at k; change evalBlock mul v=_ at replay
  let z := evalBlock mul v
  have rank : z 141=(d.position 0 : ℤ) := by
    dsimp only [z]; rw [replay]; simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,position]
  obtain ⟨final,_,_⟩ := DirectoryBank.save (w := w) (i := 25) 141 (by decide)
    (((q.union_trans (evalBlock_frame k)) 244 (by decide)).trans spill) rank low (by omega) (Rank.address_word w cap.2.1)
  have run := Sequence.blocks _ _ (Sequence.blocks _ _ (Sequence.blocks _ _ (Sequence.blocks _ _ first save) loads) (Steps.block _ safe)) final
  have actual : Steps w Machine.startRows m _ 16 := run
  obtain ⟨u,raw,f,row,idx⟩ := start_positions h r
  obtain ⟨_,tt⟩ := raw.realize
  exact ⟨u,(ReduceBasis.ArrayKernel.uniqueMemory actual tt) ▸ actual,f,row,idx⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
