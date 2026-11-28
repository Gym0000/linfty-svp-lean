import LinftySVP.Layered.Enumeration.Impl.Dispatch.Budget
import LinftySVP.Layered.Enumeration.Impl.Amplify.State

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Basic Main.Impl.Leaf

/-- After the seed call the parent packet is usable and its six-word spill
holds the same descriptor used to establish the journal. -/
def SeededState (p : Prices) (a : Input) (w : Window) (F : HProp) (m : Memory) : Prop :=
  holds ((ready a w ∗ journalRep p a (.seed a)) ∗ F) m ∧
    Copy.Stored m (w.ptr+(seeded a).length+1) (p.handle a)

def subtractTwo : Text := block [.const 6 2,.sub 5 6 5]

private theorem subtractTwo_path {p : Prices} {a : Input} {m : Memory}
    (dim : m 5 = a.n) :
    let ops : Ops := [.const 6 2,.sub 5 6 5]
    let u := evalBlock ops m
    Steps (p.window a) (block ops) m u 2 ∧
      SameOutside Amplify.counterWrites m u ∧ u 5 = 2 - (a.n : ℤ) := by
  let W := p.window a
  have bank : 256 < W.hi := Amplify.bankFits
  have width : bits (2 : ℤ) ≤ (W.env 0).width := Amplify.addr_word (by omega : 2 ≤ W.hi)
  have nWidth : addressBits a.n ≤ (W.env 0).width :=
    Amplify.counter_width (p := p) (a := a) (by omega : a.n ≤ _)
  let ops : Ops := [.const 6 2,.sub 5 6 5]
  have safe : safeBlock W ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,Main.bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,dim,width,nWidth] <;> omega
  have fr : writesIn Amplify.counterWrites ops m := by
    simp only [ops,Amplify.counterWrites,writesIn,Named.Op.lower,Main.bank,Op.writeAddress,
      Finset.mem_union,Finset.mem_Ico]
    decide
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  simp [ops,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,dim]

theorem test_word (p : Prices) (a : Input) :
    bits (2 - (a.n : ℤ)) ≤ ((p.window a).env 0).width := by
  have h := a.valid.1
  have abs : (2 - (a.n : ℤ)).natAbs ≤ a.n := by omega
  have cap' : a.n ≤ ((p.window a).env 0).width := by
    have h' := Main.Impl.Amplify.small_width a (Image.windowBounds p a).2
    have hn := Nat.le_mul_of_pos_right a.n (show 0 < a.n+2 by omega)
    omega
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (abs.trans cap')

private theorem seeded_preserved {p : Prices} {a : Input} {w : Window} {F : HProp} {m u : Memory}
    (h : SeededState p a w F m) (fr : SameOutside Amplify.counterWrites m u) :
    SeededState p a w F u := by
  have ready := h.1
  have pk : PacketData w (seeded a) m :=
    packetData (holds_mono (fun _ (h : Main.ready a w _) => h.2) (holds_left (holds_left ready)))
  rw [sep_assoc] at ready
  have out := Amplify.local_of_steps ready (fr.mono (Amplify.counterWrites_subset w))
    (Amplify.packet_kept pk fr)
  rw [← sep_assoc] at out
  refine ⟨out,?_⟩
  intro i hi
  have lo := w.above
  rw [fr _ (by
    simp only [Amplify.counterWrites,show ctl = 256 from rfl,Finset.mem_union,Finset.mem_Ico,
      Finset.mem_singleton]; omega)]
  exact h.2 i hi

theorem result_control {p : Prices} {a : Input} {w : Window} {F : HProp}
    {upper : ℕ} {y : Finset (Vec a.n)} {u : Memory}
    (h : holds (resultRep p a w upper y ∗ F) u) :
    holds (resultRep p a w upper y ∗ F) (u.update ctl 1) := by
  change holds ((packet w (p.handle a) ∗ collection p a upper y) ∗ F) u at h
  rw [sep_assoc] at h
  have frame : SameOutside Amplify.counterWrites u (u.update ctl 1) :=
    (SameOutside.refl Amplify.counterWrites u).update (by simp [Amplify.counterWrites]) _
  have pk := Amplify.packet_kept (packetData (holds_left h)) frame
  have out := replaceSlice h (fun _ => packet_domain) (frame.mono (Amplify.counterWrites_subset w)) pk.packet
  rwa [← sep_assoc] at out

theorem read_dim_sim (p : Prices) (a : Input) (w : Window) (hi : w.hi ≤ (rootWindow a).hi)
    (L : ℕ) (F : HProp) :
    USim (p.window a) L (lowered (block Amplify.dimensionOps)) (SeededState p a w F)
      (costed 3 ()) (fun _ u => SeededState p a w F u ∧ u 5 = a.n) := by
  refine USim.imp (USim.ofPath (t := block Amplify.dimensionOps) (w := p.window a) (c := 3) ()
    (out := fun u => SeededState p a w F u ∧ u 5 = a.n) ?_)
    (fun _ h => h) (fun _ _ _ h => h.2)
  intro m h
  have pk : PacketData w (seeded a) m :=
    packetData (holds_mono (fun _ (h : Main.ready a w _) => h.2) (holds_left (holds_left h.1)))
  have fg := hi.trans (Image.windowBounds p a).1
  have stored : Main.Impl.Terminal.Packet.Stored m (w.ptr+1) (seeded a) := pk.word
  rw [Main.Impl.Amplify.len_split a,Main.Impl.Merge.InputSize.basis a] at stored
  have n : m (w.ptr+1) = a.n :=
    Main.Impl.Terminal.Packet.head (by simpa only [List.cons_append] using stored)
  have hLen := Main.Impl.Amplify.len_ge a
  have room := pk.room
  have ptrRoom : w.ptr+1 < (p.window a).hi := by
    have hn := a.valid.1
    change (seeded a).length ≥ _ at hLen
    omega
  obtain ⟨head,fh,read,_⟩ := Amplify.dimension_path ptrRoom pk.base n
  exact ⟨_,3,head,le_rfl,seeded_preserved h fh,read⟩

theorem subtract_sim (p : Prices) (a : Input) (w : Window) (L : ℕ) (F : HProp) :
    USim (p.window a) L (lowered subtractTwo) (fun u => SeededState p a w F u ∧ u 5 = a.n)
      (costed 2 ()) (fun _ u => SeededState p a w F u ∧ u 5 = 2-(a.n : ℤ)) := by
  refine USim.imp (USim.ofPath (t := subtractTwo) (w := p.window a) (c := 2) ()
    (out := fun u => SeededState p a w F u ∧ u 5 = 2-(a.n : ℤ)) ?_)
    (fun _ h => h) (fun _ _ _ h => h.2)
  intro m ⟨h,r⟩
  obtain ⟨path,fr,cmp⟩ := subtractTwo_path (p := p) r
  exact ⟨_,2,path,le_rfl,seeded_preserved h fr,cmp⟩

end LinftySVP.Layered.Enumeration.Impl.Dispatch
