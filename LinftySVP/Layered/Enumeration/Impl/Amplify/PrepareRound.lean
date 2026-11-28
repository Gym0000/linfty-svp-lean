import LinftySVP.Layered.Enumeration.Impl.Amplify.RoundHead
import LinftySVP.Layered.Enumeration.Impl.Amplify.CopyChild
import LinftySVP.Layered.Enumeration.Impl.Amplify.CallMemory

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf
open Main.Impl.Calls (Owned owned_keep)

abbrev roundChild (p : Prices) (a : Input) (w : Window) :=
  childWindow w (payload p a).length 1

theorem round_fits {p : Prices} {a : Input} {w : Window}
    (h : sized w a (treeDepth a.n+26) (payload p a)) :
    sized (roundChild p a w) a (treeDepth a.n+20) (payload p a) := by
  have pages := packet_capacity a.n a.S
  have seedLen := seeded_size a
  have len : (payload p a).length+1 ≤ page a.n a.S := by
    simp only [packetPadding] at pages
    simp only [payload,List.length_append,handle_length]
    omega
  have extra : 2 ≤ page a.n a.S := by unfold packetPadding at pages; omega
  have cap' := h.1
  have slots : 2*page a.n a.S+(treeDepth a.n+20)*page a.n a.S ≤ (treeDepth a.n+26)*page a.n a.S := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,h.2⟩
  change w.ptr+(payload p a).length+1+1+1+(payload p a).length+1+
    (treeDepth a.n+20)*page a.n a.S ≤ w.hi
  omega

theorem parked_writes {w : Window} {gap c : ℕ} (lo : w.ptr ≤ gap) (hi : c ≤ w.hi) :
    callerWrites gap c ⊆ footprint w := by
  intro i h
  rcases Finset.mem_union.mp h with h | h
  · exact regs_subset _ h
  · exact packet_cell (lo.trans (Finset.mem_Ico.mp h).1) ((Finset.mem_Ico.mp h).2.trans_le hi)

theorem prepare_round_path {p : Prices} {a : Input} {w : Window}
    {F : HProp} {left : ℕ} {m : MinSet a.B} {mem : Memory}
    (lim : w.hi ≤ (rootWindow a).hi) (count : left ≤ a.n + 1)
    (h : LoopState p a w F left m mem) :
    let c := roundChild p a w
    let saved : List ℤ := [(left : ℤ)]
    let P := localPre c a (treeDepth a.n+20) (payload p a)
    let J := collection p a (collectionLimit a left) m.S
    ∃ u, Steps (p.window a) prepareRound mem u (8*(payload p a).length+20) ∧
      holds (staged w c ((P ∗ J) ∗ Image.callFrame w c (payload p a) saved) ∗ F) u := by
  let W := p.window a
  let xs := payload p a
  let g := w.ptr+xs.length+1
  let c := roundChild p a w
  let J := collection p a (collectionLimit a left) m.S
  have lo := w.above
  have cab := c.above
  have split : c.ptr = g+1+1 := rfl
  have high : w.hi ≤ W.hi := lim.trans (Image.windowBounds p a).1
  have localPre := holds_left (holds_left h.1)
  have size := round_fits localPre.choose_spec.1
  have fit := size.1.trans' (Nat.le_add_right ..)
  change c.ptr+xs.length+1 ≤ w.hi at fit
  have room : w.ptr+xs.length+3 < W.hi := by omega
  have pk := packetData (holds_mono (fun _ hh => hh.2) localPre)
  have ws : bits (left : ℤ) ≤ (W.env 0).width := counter_width count
  obtain ⟨safe,fh,args,cur,spill,link⟩ := round_head pk h.2 ws room
  let t := evalBlock prepareRoundHead mem
  have parent : Copy.Stored t w.ptr ((xs.length : ℤ)::xs) := by
    apply stored_keep fh (stored_cons pk.head pk.word)
    change ∀ i < ((xs.length : ℤ) :: xs).length, w.ptr+i ∉ callerWrites g c.ptr
    intro i hi
    simp only [callerWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,List.length_cons] at *
    omega
  obtain ⟨u,copy,fc,b,cp,z,child,behind⟩ := copy_child (c := c) (xs := xs) high rfl (by omega) fit
    (by omega : 257 < w.ptr+1) (by omega : w.ptr+1+xs.length ≤ W.hi)
    (by omega : w.ptr+1+xs.length ≤ c.ptr+1) cur args (stored_tail parent) (packet_width p a)
  have own := h.1
  rw [sep_assoc] at own
  have scope : callerWrites g c.ptr ⊆ footprint w := parked_writes (by dsimp [g]; omega) (by omega)
  have frame := (fh.mono scope).trans fc
  have hu := owned_keep (owns_local own) frame
  rw [← sep_assoc] at hu
  have savedData : Copy.Stored u g ([(left : ℤ)] : List ℤ) := by
    intro i hi
    have iz : i = 0 := by simpa using hi
    subst i
    exact (behind g (by omega) (by omega)).trans spill
  have e : (8*xs.length+20) = 12+(8*xs.length+8) := by omega
  refine ⟨u,?_,?_⟩
  · rw [e]
    exact (Steps.block _ safe).seq copy
  · have keepLink : u (c.ptr-1) = w.ptr := (behind (c.ptr-1) (by omega) (by omega)).trans link
    exact stage_owned hu b cp z
      (fun i hi => (behind _ (by omega) (by simp only [List.length_cons] at hi; omega)).trans (parent i hi))
      savedData keepLink child size

end LinftySVP.Layered.Enumeration.Impl.Amplify
