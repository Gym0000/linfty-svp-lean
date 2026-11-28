import LinftySVP.Layered.Enumeration.Impl.Dispatch.Row
import LinftySVP.Layered.Enumeration.Impl.Amplify.CallMemory
import LinftySVP.Layered.Enumeration.Impl.Amplify.PacketBlocks

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Merge
open Main.Impl.Calls (Owned owned_domain)
open Main.Impl.Leaf

abbrev seedChild (a : Input) := Amplify.childWindow (rootWindow a) (seeded a).length 6

theorem spill_room (a : Input) :
    (rootWindow a).ptr+(seeded a).length+7 ≤ (rootWindow a).hi := by
  have boot := seeded_size a
  have pages := packet_capacity a.n a.S
  have pd : 6 ≤ page a.n a.S := by
    unfold packetPadding at pages
    omega
  have avail := (seeded_sized a).1
  have one : 1 ≤ treeDepth a.n+30 := by omega
  have le := Nat.le_mul_of_pos_left (page a.n a.S) one
  exact (show (rootWindow a).ptr+(seeded a).length+7 ≤
    (rootWindow a).ptr+(seeded a).length+1+(treeDepth a.n+30)*page a.n a.S by omega).trans avail

private def restoreWrites : Finset ℕ := {13,21,22,257}

private theorem restore_path {W : Window} {m : Memory} {b len : ℕ} (above : 257 < b)
    (room : b+len+1 ≤ W.hi) (base : m 0 = b) (br : m 1 = 257) (head : m b = len) :
    let u := evalBlock (Amplify.parentEnd ++ [.store 1 22]) m
    Steps W receiveSeed m u 5 ∧ SameOutside restoreWrites m u ∧
      u 257 = (b+len+1 : ℕ) := by
  let trace : List Words.Instruction :=
    [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len) 1,
      .store 1 22 257 (b+len+1)]
  have n : b ≠ 13 := by omega
  have good : Words.valid W restoreWrites trace m := by
    simp [trace,restoreWrites,Words.valid,Words.Instruction.legal,Words.Instruction.dest,
      Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,base,br,head,n]
    omega
  obtain ⟨safe,fr,result⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock (Amplify.parentEnd ++ [.store 1 22]) m = _ at result
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [result]
  simp [trace,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value]

theorem receive_seed_path (p : Prices) (a : Input) {F : HProp} {m : Memory}
    (ret : Amplify.Returned p a (rootWindow a) (seeded a) (p.handle a) (journalRep p a (.seed a)) F m) :
    ∃ u, Steps (p.window a) receiveSeed m u 5 ∧ SeededState p a (rootWindow a) F u := by
  let w := rootWindow a
  let xs := seeded a
  have room : w.ptr+xs.length+1 ≤ w.hi := (seeded_sized a).1.trans' (Nat.le_add_right ..)
  have bound := Image.windowBounds p a
  have parentHead : m w.ptr = xs.length := by
    exact Main.Impl.Terminal.Packet.head ret.parentData
  obtain ⟨run,fr,br⟩ := restore_path w.above (room.trans bound.1) ret.base ret.brkReg parentHead
  let u := evalBlock (Amplify.parentEnd ++ [.store 1 22]) m
  have keep (i : ℕ) (hi : 257 < i) : u i = m i := fr i (by
    simp only [restoreWrites,Finset.mem_insert,Finset.mem_singleton]; omega)
  have parent : PacketData w xs u := by
    refine ⟨(fr 0 (by decide)).trans ret.base,(fr 1 (by decide)).trans ret.brkReg,
      (fr 2 (by decide)).trans ret.top,br,room,(keep w.ptr w.above).trans parentHead,?_⟩
    intro i hi
    have word := ret.parentData (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
    have base := w.above
    have loc : w.ptr+1+i = w.ptr+(i+1) := by omega
    exact (keep _ (by omega)).trans (loc.symm ▸ word)
  have sub : restoreWrites ⊆ footprint w := (by decide : restoreWrites ⊆ Finset.range 258).trans
    (Amplify.regs_subset w)
  have out : holds (ready a w ∗ (journalRep p a (.seed a) ∗ F)) u :=
    replaceSlice ret.owned (fun _ => owned_domain) (fr.mono sub) ⟨seeded_sized a,parent.packet⟩
  rw [← sep_assoc] at out
  refine ⟨u,run,out,?_⟩
  intro i hi
  have above : 257 < (rootWindow a).ptr := w.above
  exact (keep _ (by omega)).trans (ret.spillData i hi)

theorem receive_solver_path (p : Prices) (a : Input) {F : HProp} {m : Memory}
    {upper : ℕ} {y : Finset (Vec a.n)} (cap' : upper ≤ p.slots a)
    (ret : Amplify.Returned p a (rootWindow a) (seeded a) (p.handle a) (collection p a upper y) F m) :
    ∃ u, Steps (p.window a) (Amplify.returnHandle 0) m u 65 ∧
      holds (resultRep p a (rootWindow a) (p.slots a) y ∗ F) u := by
  let w := rootWindow a
  let xs := seeded a
  have sr : w.ptr+xs.length+7 ≤ w.hi := spill_room a
  have hr : (rootWindow a).ptr+7 ≤ (rootWindow a).hi := by change w.ptr+7 ≤ w.hi; omega
  have parentHead : m w.ptr = xs.length := by
    exact Main.Impl.Terminal.Packet.head ret.parentData
  obtain ⟨u,run,fr,pk⟩ := Amplify.returnHandle_path (parent := xs) (rewind := 0) le_rfl
    ret.base ret.brkReg ret.top parentHead (Nat.zero_le _) (by decide) hr
      (by simpa only [Nat.sub_zero,Nat.add_assoc] using sr)
      (by simpa only [Nat.sub_zero] using ret.spillData)
  have out := replaceSlice ret.owned (fun _ => owned_domain) fr pk.packet
  have up : collection p a upper y ⊢ₕ collection p a (p.slots a) y :=
    fun _ ⟨j,hj,act,rep⟩ => ⟨j,hj.trans cap',act,rep⟩
  have h := holds_mono (sep_mono entails_refl (sep_mono up entails_refl)) out
  rw [← sep_assoc] at h
  exact ⟨u,run,h⟩

end LinftySVP.Layered.Enumeration.Impl.Dispatch
