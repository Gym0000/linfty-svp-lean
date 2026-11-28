import LinftySVP.Layered.Impl.Dispatch.Code
import LinftySVP.Layered.Impl.Amplify.Start

/-! The two branches share the parent packet and the page calculation. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Calls
open Amplify (Frame len gap child child_ptr len_ge wordsB_len stored_cons stored_keep
  input_reads input_basis regs_frame regs_out size_le_page size_le_width power_width)

abbrev request (a : Input) : Request a .dispatch := .dispatch

def addressCost (a : Input) : ℕ := 34*a.S+5*a.n+99

theorem frame_of_ready {a : Input} {w : Window} (h : sized w a (treeDepth a.n+30) (seeded a)) :
    Frame a w :=
  ⟨⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ (show treeDepth a.n+26 ≤ treeDepth a.n+30 by omega)) _).trans h.1,
    h.2⟩⟩

theorem packet_stored {a : Input} {w : Window} {m : Memory} (pk : PacketData w (seeded a) m) :
    Stored m w.ptr ((len a : ℤ) :: seeded a) :=
  stored_cons.mpr ⟨pk.head, pk.word⟩

/-- The address calculation writes only scratch registers and leaves the packet and
break intact. Register 64 then holds the frozen child pointer. -/
theorem address_path {a : Input} {w : Window} (fr : Frame a w) {m : Memory}
    (pk : PacketData w (seeded a) m) :
    ∃ u k, Steps w address m u k ∧ k ≤ addressCost a ∧
      SameOutside (Finset.Ico 3 257) m u ∧
      u 64 = (child a w).ptr ∧ u 12 = 0 ∧ u 13 = 1 := by
  have above := w.above
  have room := fr.room
  have croom := fr.child_room
  have cp := child_ptr a w
  have g0 : gap a w = w.ptr+len a+1 := rfl
  have lge := len_ge a
  have npos := a.valid.1
  have nb : a.n ≤ a.n*a.n := Nat.le_mul_of_pos_right _ npos
  have sb := size_le_page a
  have input := packet_stored pk
  obtain ⟨_, hn⟩ := input_reads input
  obtain ⟨s₁,f₁',v12,v13,v14,v15,v40⟩ := Amplify.start_head (w := w) above
    (by omega) (by omega) pk.base hn
  let u₁ := evalBlock Amplify.startHead m
  have f₁ := regs_frame f₁' (by decide)
  have basis := input_basis input
  rw [Merge.InputSize.basis] at basis
  have data : Stored u₁ (w.ptr+2) (Merge.InputSize.words a) := by
    intro i hi
    rw [regs_out f₁ (by omega)]
    simpa only [show w.ptr+1+1+i = w.ptr+2+i by omega] using (stored_cons.mp basis).2 i hi
  have wordsLen := Merge.InputSize.length a
  obtain ⟨u₂,k₂,s₂,h₂,f₂',v80⟩ := Merge.InputSize.steps a u₁
    ((regs_out f₁ (by omega)).trans pk.base) v40 v12 v13 v14 v15 data
    (by omega) (by omega) (size_le_width a fr.fit)
  have f₂ := regs_frame f₂' (by decide)
  have wid : ∀ i ≤ a.n, (3^i).size ≤ (w.env 0).width :=
    fun _ hi => power_width a fr.fit (by omega) hi
  obtain ⟨u₃,s₃,f₃',v42⟩ := Merge.Powers.dynamic (w := w) (m := u₂) 42 15 40 3 a.n
    (by decide) (by decide) ((f₂' 15 (by decide)).trans v15) ((f₂' 40 (by decide)).trans v40)
    ((f₂' 12 (by decide)).trans v12) ((f₂' 13 (by decide)).trans v13)
    (by omega) (by omega) wid (by simpa using wid 1 npos)
  have f₃ := regs_frame (d := {42,212,ctl}) f₃' (by decide)
  obtain ⟨s₄,f₄',v58⟩ := Amplify.count_zero (w := w) (m := u₃) (by omega)
  let u₄ := evalBlock [.const 58 0] u₃
  let regs : Finset ℕ := Merge.InputSize.writes ∪ ({42,212,ctl,58} : Finset ℕ)
  have kept : SameOutside regs u₁ u₄ := (f₂'.mono (by decide)).trans
    ((f₃'.mono (by decide)).trans (f₄'.mono (by decide)))
  have preserved := f₁.trans (f₂.trans (f₃.trans (regs_frame f₄' (by decide))))
  have oldBreak : u₄ 257 = gap a w :=
    (regs_out preserved (by omega)).trans pk.brk
  obtain ⟨u₅,k₅,s₅,h₅,f₅',out⟩ := Merge.Addresses.steps (w := w) a u₄ (gap a w) 0
    ((kept 40 (by decide)).trans v40) ((f₄' 80 (by decide)).trans (f₃' 80 (by decide) |>.trans v80))
    ((f₄' 42 (by decide)).trans v42) v58 ((kept 12 (by decide)).trans v12)
    ((kept 13 (by decide)).trans v13) ((kept 14 (by decide)).trans v14)
    ((regs_out preserved (by omega)).trans pk.brkReg) oldBreak (by omega) (by omega) (Nat.zero_le _)
  have f₅ := regs_frame f₅' (by decide)
  refine ⟨u₅,_,s₁.seq (s₂.seq (s₃.seq (s₄.seq s₅))),?_,preserved.trans f₅,?_,?_,?_⟩
  · unfold addressCost; omega
  · exact out.child.trans (congrArg (fun i : ℕ => (i : ℤ)) cp.symm)
  · exact (f₅' 12 (by decide)).trans ((kept 12 (by decide)).trans v12)
  · exact (f₅' 13 (by decide)).trans ((kept 13 (by decide)).trans v13)

end LinftySVP.Layered.Main.Impl.Dispatch
