import LinftySVP.Layered.Enumeration.Impl.Amplify.Budget
import LinftySVP.Layered.Enumeration.Impl.Amplify.CallFrame
import LinftySVP.Layered.Enumeration.Impl.Amplify.Simulation

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf Main.Impl.Basic
open scoped Classical

abbrev payload (p : Prices) (a : Input) := seeded a ++ p.handle a
abbrev collectionLimit (a : Input) (left : ℕ) :=
  1 + (a.n + 1 - left)*basicCredit a

def LoopState (p : Prices) (a : Input) (w : Window)
    (F : HProp) (left : ℕ) (m : MinSet a.B) (u : Memory) : Prop :=
  holds ((localPre w a (treeDepth a.n+26) (payload p a) ∗
    collection p a (collectionLimit a left) m.S) ∗ F) u ∧ u 4 = (left : ℤ)

theorem minima_unique {a : Input} {m m' : MinSet a.B} (same : m.S = m'.S) : m = m' := by
  obtain ⟨x,hx⟩ := m.nonempty
  have eq := (m.atRadius x hx).symm.trans (m'.atRadius x (same ▸ hx))
  cases m
  cases m'
  cases eq
  cases same
  rfl

theorem LoopState.unique {p : Prices} {a : Input} {w : Window}
    {F : HProp} {left : ℕ} {m m' : MinSet a.B} {u : Memory}
    (h : LoopState p a w F left m u) (h' : LoopState p a w F left m' u) : m = m' := by
  apply minima_unique
  have active (m : MinSet a.B) (h : LoopState p a w F left m u) :
      readCollection p a u = m.S := by
    obtain ⟨d,j,_,hj,rep⟩ := holds_right (holds_left h.1)
    exact (readCollection_of_journal p a j u ⟨d,rep⟩).trans hj
  exact (active m h).symm.trans (active m' h')

theorem packet_kept {w : Window} {m u : Memory} {xs : List ℤ}
    (d : PacketData w xs m) (f : SameOutside counterWrites m u) : PacketData w xs u := by
  have lo := w.above
  have keep (i : ℕ) (h : i ≤ 2 ∨ 257 ≤ i) : u i = m i := by
    apply f
    simp only [counterWrites,show ctl = 256 from rfl,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]
    omega
  exact ⟨(keep 0 (Or.inl (by decide))).trans d.base,(keep 1 (Or.inl (by decide))).trans d.brkReg,
    (keep 2 (Or.inl (by decide))).trans d.top,(keep 257 (Or.inr le_rfl)).trans d.brk,d.room,
    (keep w.ptr (Or.inr (by omega))).trans d.head,fun i hi =>
      (keep (w.ptr+1+i) (Or.inr (by omega))).trans (d.word i hi)⟩

theorem counterWrites_subset (w : Window) : counterWrites ⊆ footprint w := by
  intro i hi
  apply regs_subset
  simp only [counterWrites,show ctl = 256 from rfl,Finset.mem_union,Finset.mem_Ico,
    Finset.mem_singleton] at hi
  exact Finset.mem_range.mpr (by omega)

private theorem local_packet {a : Input} {w : Window} {xs : List ℤ} {levels : ℕ} {m : Memory}
    (h : holds (localPre w a levels xs) m) : PacketData w xs m :=
  packetData (holds_mono (fun _ h => h.2) h)

theorem local_of_steps {a : Input} {w : Window} {xs : List ℤ} {levels : ℕ} {m u : Memory}
    {F : HProp} (h : holds (localPre w a levels xs ∗ F) m)
    (frame : SameOutside (footprint w) m u) (data : PacketData w xs u) :
    holds (localPre w a levels xs ∗ F) u := by
  have fit : sized w a levels xs := (holds_left h).choose_spec.1
  exact replaceSlice h (fun _ hb => packet_domain hb.2) frame ⟨fit,data.packet⟩

theorem LoopState.control {p : Prices} {a : Input} {w : Window}
    {F : HProp} {left : ℕ} {m : MinSet a.B} {u : Memory}
    (h : LoopState p a w F left m u) : LoopState p a w F left m (u.update ctl 1) := by
  have fr : SameOutside counterWrites u (u.update ctl 1) :=
    (SameOutside.refl counterWrites u).update (by simp [counterWrites]) _
  have pk := local_packet (holds_left (holds_left h.1))
  have hh := h.1
  rw [sep_assoc] at hh
  have res := local_of_steps hh (fr.mono (counterWrites_subset w)) (packet_kept pk fr)
  rw [← sep_assoc] at res
  exact ⟨res,by simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.2⟩

theorem seeded_dimension {p : Prices} {a : Input} {w : Window} {m : Memory}
    (d : PacketData w (payload p a) m) : m (w.ptr+1) = a.n := by
  have basis := Main.Impl.Terminal.Packet.left (xs := seeded a) d.word
  rw [Main.Impl.Amplify.len_split a,Main.Impl.Merge.InputSize.basis a] at basis
  exact Main.Impl.Terminal.Packet.head (by simpa only [List.cons_append] using basis)

private theorem seed_collection {p : Prices} {a : Input} :
    journalRep p a (.seed a) ⊢ₕ collection p a 1 (MinSet.seed (initial a.B a.valid)).S :=
  fun _ rep => ⟨Journal.seed a,le_rfl,(Journal.seed_agrees a).2.2,rep⟩

theorem start_sim (p : Prices) (a : Input) (w : Window)
    (hi : w.hi ≤ (rootWindow a).hi) (L : ℕ) (F : HProp) :
    USim (p.window a) L (lowered (.seq countText .skip))
      (fun m => holds ((localPre w a (treeDepth a.n+26) (payload p a) ∗ journalRep p a (.seed a)) ∗ F) m)
      (costed 4 (MinSet.seed (initial a.B a.valid)))
      (LoopState p a w F (a.n + 1)) := by
  refine USim.imp (USim.ofPath (t := .seq countText .skip) (w := p.window a)
    (c := 4) (MinSet.seed (initial a.B a.valid)) (out :=
      LoopState p a w F (a.n + 1) (MinSet.seed (initial a.B a.valid))) ?_) (fun _ h => h) ?_
  · intro m h
    have pk := local_packet (holds_left (holds_left h))
    have room := pk.room
    have size : 6 ≤ (payload p a).length := by simp [payload,handle_length]
    have glob := hi.trans (Image.windowBounds p a).1
    obtain ⟨u,run,fr,count⟩ := count_path (p := p) (a := a) (by omega) pk.base (seeded_dimension pk)
    have inp := h
    rw [sep_assoc] at inp
    have stay := local_of_steps inp (fr.mono (counterWrites_subset w)) (packet_kept pk fr)
    rw [← sep_assoc] at stay
    have initialLimit : collectionLimit a (a.n + 1) = 1 := by simp [collectionLimit]
    have post := holds_mono (sep_mono (sep_mono entails_refl seed_collection) entails_refl) stay
    refine ⟨u,_,?_,le_rfl,?_⟩
    · simpa only [Nat.add_zero] using run.seq (Steps.skip _ u)
    · exact ⟨initialLimit.symm ▸ post,count⟩
  · intro b m _ h
    exact h.1.symm ▸ h.2

private theorem finish_steps {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (pk : PacketData w (payload p a) m) :
    ∃ u, Steps (p.window a) (returnHandle 6) m u 65 ∧
      SameOutside (footprint w) m u ∧ PacketData w (p.handle a) u := by
  have len : (payload p a).length = (seeded a).length+6 := by simp [payload,handle_length]
  have room := pk.room
  have suffix := Main.Impl.Terminal.Packet.right (xs := seeded a) pk.word
  have off : w.ptr+(payload p a).length+1-6 = (w.ptr+1)+(seeded a).length := by omega
  exact returnHandle_path (parent := payload p a) (rewind := 6) hi pk.base pk.brkReg pk.top pk.head
    (by omega) (by omega) (by omega) (by omega) (off.symm ▸ suffix)

theorem finish_sim (p : Prices) (a : Input) (w : Window)
    (hi : w.hi ≤ (rootWindow a).hi) (res : p.Valid) (L : ℕ) (F : HProp) (m : MinSet a.B) :
    USim (p.window a) L (lowered (returnHandle 6)) (LoopState p a w F 0 m)
      (costed 65 m.S) (fun y u => holds (resultRep p a w (p.slots a) y ∗ F) u) := by
  refine USim.imp (USim.ofPath (t := returnHandle 6) (w := p.window a) (c := 65) m.S
    (out := fun u => holds (resultRep p a w (p.slots a) m.S ∗ F) u) ?_) (fun _ h => h) ?_
  · intro u h
    obtain ⟨z,run,fr,out⟩ := finish_steps hi (local_packet (holds_left (holds_left h.1)))
    have hp := h.1
    rw [sep_assoc] at hp
    have after := replaceSlice hp (fun _ hw => packet_domain hw.2) fr out.packet
    have upper : collection p a (collectionLimit a 0) m.S ⊢ₕ collection p a (p.slots a) m.S := by
      intro d hd
      obtain ⟨j,b,hj,rep⟩ := hd
      exact ⟨j,b.trans (by simpa only [collectionLimit,Nat.sub_zero] using roundCapacity res a),hj,rep⟩
    have post := holds_mono (sep_mono entails_refl (sep_mono upper entails_refl)) after
    rw [← sep_assoc] at post
    exact ⟨z,65,run,le_rfl,post⟩
  · intro y u _ h
    exact h.1.symm ▸ h.2

end LinftySVP.Layered.Enumeration.Impl.Amplify
