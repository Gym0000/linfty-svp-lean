import LinftySVP.Layered.Impl.Dispatch.Address
import LinftySVP.Layered.Impl.Dispatch.Blocks

/-! The copy happens above the parked parent. Its output, the backlink and
the exact gap give the entry representation expected by the child call. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Calls
open Amplify (Frame child gap len len_ge wordsB_len len_split input_basis stored_cons
  stored_keep regs_out copy_reg_out copy_outside packet_of)

def payload (a : Input) (small : Bool) : List ℤ := if small then wordsB a.B else seeded a

def prepareCost (a : Input) : ℕ := addressCost a + 8*len a + 18

structure Prepared (a : Input) (w : Window) (xs : List ℤ) (m : Memory) : Prop where
  staged : Amplify.Staged a w xs m
  savedChild : m (gap a w) = (child a w).ptr

theorem prepare_path {a : Input} {w : Window} (fr : Frame a w) {m : Memory}
    (pk : PacketData w (seeded a) m) (small : Bool) (rank : small = true → a.n = 1) :
    ∃ u k, Steps w (prepareWith (lengthOp small)) m u k ∧ k ≤ prepareCost a ∧
      SameOutside (footprint w) m u ∧ Prepared a w (payload a small) u := by
  let C := (child a w).ptr
  let G := gap a w
  let xs := payload a small
  have above := w.above
  have cab : 257 < C := (child a w).above
  have order : G+3+2*a.n < C-1 := Frame.gap_room (a := a) (w := w)
  have g0 : G = w.ptr+len a+1 := rfl
  have cRoom : C+len a+1 ≤ w.hi := fr.child_room
  have lge := len_ge a
  have fit : xs.length ≤ len a := by
    cases small
    · exact le_rfl
    · change (wordsB a.B).length ≤ len a
      rw [wordsB_len]; omega
  have width : ∀ z ∈ xs, bits z ≤ (w.env 0).width := by
    intro z hz
    apply Amplify.seeded_word fr.fit
    cases small
    · exact hz
    · rw [len_split]
      exact List.mem_append_left _ hz
  have input := packet_stored pk
  have data : Stored m (w.ptr+1) xs := by
    cases small
    · exact pk.word
    · exact input_basis input
  obtain ⟨u₁,k₁,path₁,kb₁,frame₁,ptr₁,zero₁,one₁⟩ := address_path fr pk
  have length₁ : if small then xs.length = 3 else u₁ w.ptr = xs.length := by
    cases small
    · exact (regs_out frame₁ (by omega)).trans pk.head
    · change (wordsB a.B).length = 3
      rw [wordsB_len,rank rfl]
  obtain ⟨path₂,frame₂,save₂,link₂,len₂,cursors₂⟩ := prepare_head (w := w) (P := w.ptr)
    (G := G) (C := C) (k := xs.length) small above (by omega) (by omega) (by omega)
    ((regs_out frame₁ (by omega)).trans pk.base) ((regs_out frame₁ (by omega)).trans pk.brkReg)
    ((regs_out frame₁ (by omega)).trans pk.brk) ptr₁ zero₁ one₁ length₁
  let u₂ := evalBlock (lengthOp small :: prepareHead) u₁
  have kept₂ (x : ℕ) (hx : x < 3 ∨ x = 12 ∨ x = 13 ∨ x = 64 ∨
      (w.ptr ≤ x ∧ x < G)) : u₂ x = u₁ x := by
    apply frame₂
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  obtain ⟨u₃,path₃,frame₃,wrote₃⟩ := Leaf.Copy.path (w := w) (xs := xs)
    (src := w.ptr+1) (dst := C+1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) cursors₂
    (stored_keep data (fun j hj =>
      (kept₂ _ (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))).trans (regs_out frame₁ (by omega))))
    width
  have kept₃ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) : u₃ x = u₂ x :=
    frame₃ x (copy_reg_out (by omega) hx)
  obtain ⟨path₄,frame₄,head₄,break₄,newPtr,newZero⟩ := prepare_tail (w := w) cab (by omega)
    ((kept₃ 64 (by omega)).trans ((kept₂ 64 (by omega)).trans ptr₁))
    ((kept₃ 42 (by omega)).trans len₂)
    ((kept₃ 12 (by omega)).trans ((kept₂ 12 (by omega)).trans zero₁))
    ((kept₃ 13 (by omega)).trans ((kept₂ 13 (by omega)).trans one₁))
    ((kept₃ 1 (by omega)).trans ((kept₂ 1 (by omega)).trans ((regs_out frame₁ (by omega)).trans pk.brkReg)))
  let u := evalBlock prepareTail u₃
  have kept₄ (x : ℕ) (hx : x ≠ C ∧ x ≠ 94 ∧ x ≠ 257 ∧ x ≠ 7 ∧ x ≠ 8) :
      u x = u₃ x := frame₄ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have regs (x : ℕ) (hx : x < 3) : u x = m x :=
    (kept₄ x (by omega)).trans ((kept₃ x (by omega)).trans
      ((kept₂ x (by omega)).trans (regs_out frame₁ (by omega))))
  have f : SameOutside (footprint w) m u := by
    refine (frame₁.mono ?_).trans ((frame₂.mono ?_).trans
      ((frame₃.mono (Leaf.Copy.writes_subset (by omega) (by omega))).trans (frame₄.mono ?_)))
    all_goals
      intro x hx
      simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at hx
      simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
      omega
  refine ⟨u,_,path₁.seq (path₂.seq (path₃.seq path₄)),?_,f,⟨?_,?_⟩⟩
  · unfold prepareCost
    omega
  · refine ⟨(regs 0 (by omega)).trans pk.base,newPtr,newZero,?_,?_,?_⟩
    · rw [kept₄ _ (by omega),frame₃ _ (copy_outside (by omega) (by omega) (Or.inl (by omega)))]
      exact link₂
    · apply stored_keep input
      intro i hi
      change i < len a + 1 at hi
      rw [kept₄ _ (by omega),frame₃ _ (copy_outside (by omega) (by omega) (Or.inl (by omega))),
        kept₂ _ (by omega),regs_out frame₁ (by omega)]
    · have output : Stored u C ((xs.length : ℤ) :: xs) :=
        stored_cons.mpr ⟨head₄,stored_keep wrote₃ (fun i _ => kept₄ _ (by omega))⟩
      have top : u 2 = (child a w).hi := by
        rw [Amplify.child_hi]
        exact (regs 2 (by omega)).trans pk.top
      have room : C+xs.length+1 ≤ (child a w).hi := by
        rw [Amplify.child_hi]
        exact (by omega)
      exact packet_of (c := child a w) (xs := xs) (u := u) cab
        ((regs 1 (by omega)).trans pk.brkReg) top break₄ room output
  · rw [kept₄ _ (by omega),frame₃ _ (copy_outside (by omega) (by omega) (Or.inl (by omega)))]
    exact save₂

end LinftySVP.Layered.Main.Impl.Dispatch
