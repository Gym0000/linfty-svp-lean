import LinftySVP.Layered.Impl.Dispatch.Address
import LinftySVP.Layered.Impl.Dispatch.Blocks

/-! Consume the actual returned vector, restore the root packet header and
set the break to the end of the candidate. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Dispatch
open Algorithm Structured Model Kit Calls Compose
open Amplify (Frame gap child len len_ge wordsV_len input_reads returned_regs
  stored_keep copy_reg_out end_tail)

def receiveCost (a : Input) : ℕ := 16*a.n+21

/-- The step count is independent of the word envelope used to certify
the copy. Placement always uses the same physical high endpoint. -/
theorem receive_path {a : Input} {w exec : Window} (fr : Frame a w) (heap : exec.hi = w.hi)
    {v : Candidate a.B} {m₀ m : Memory} (save : m₀ (gap a w) = (child a w).ptr)
    (ret : Returned (request a) w (child a w) (wordsV v.val) m₀ m)
    (width : ∀ z ∈ wordsV v.val, bits z ≤ (exec.env 0).width) :
    ∃ u, Steps exec receiveSmallSolver m u (receiveCost a) ∧
      SameOutside (footprint w) m u ∧ PacketData w (wordsV v.val) u := by
  have above := w.above
  let C := (child a w).ptr
  let G := gap a w
  have g0 : G = w.ptr + len a + 1 := rfl
  have order : G+3+2*a.n < C-1 := Frame.gap_room (a := a) (w := w)
  have lge := len_ge a
  have cRoom : C+len a+1 ≤ w.hi := fr.child_room
  have cPtr : m G = C :=
    (ret.gap G (Finset.mem_Ico.mpr ⟨le_rfl,by change G < C-1; omega⟩)).trans save
  obtain ⟨oldLen,dim⟩ := input_reads ret.input
  obtain ⟨brk,top,data⟩ := returned_regs ret.child
  obtain ⟨head,headFrame,cursor,size,one⟩ := receive_head (w := exec) g0 above
    (by omega) (by omega) (by omega) ret.base oldLen dim cPtr
  let u₁ := evalBlock receiveHead m
  have kept₁ (x : ℕ) (hx : x < 3 ∨ 257 ≤ x) : u₁ x = m x :=
    headFrame x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have lenV := wordsV_len v.val
  obtain ⟨u₂,copy,copyFrame,stored⟩ := Leaf.Copy.path (w := exec) (xs := wordsV v.val)
    (src := C+1) (dst := w.ptr+1) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (by rw [lenV]; exact cursor)
    (stored_keep data (fun i _ => kept₁ _ (by omega))) width
  have kept₂ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) : u₂ x = u₁ x :=
    copyFrame x (copy_reg_out (by omega) hx)
  obtain ⟨tail,tailFrame,head₃,break₃⟩ := end_tail (w := exec)
    ((kept₂ 0 (by omega)).trans ((kept₁ 0 (by omega)).trans ret.base))
    ((kept₂ 42 (by omega)).trans size) ((kept₂ 13 (by omega)).trans one)
    ((kept₂ 1 (by omega)).trans ((kept₁ 1 (by omega)).trans brk)) above (by omega)
  let u := evalBlock Amplify.endTail u₂
  have frame : SameOutside (footprint w) m u := by
    refine (headFrame.mono ?_).trans ((copyFrame.mono (Leaf.Copy.writes_subset (w := w) (by omega) (by omega))).trans
      (tailFrame.mono ?_))
    all_goals
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
      omega
  refine ⟨u,?_,frame,?_⟩
  · have path := head.seq (copy.seq tail)
    rw [lenV] at path
    have cost : 13 + ((8*(2*a.n)+4)+4) = receiveCost a := by unfold receiveCost; omega
    rw [cost] at path
    exact path
  · have regs (x : ℕ) (hx : x < 3) : u x = m x :=
      (tailFrame x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
        ((kept₂ x (by omega)).trans (kept₁ x (by omega)))
    refine ⟨(regs 0 (by omega)).trans ret.base,(regs 1 (by omega)).trans brk,
      (regs 2 (by omega)).trans top,by rw [break₃,lenV],by omega,by rw [head₃,lenV],?_⟩
    intro i hi
    rw [tailFrame _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)]
    exact stored i hi

/-- A word bound is unnecessary for the unpriced stopping law. Enlarge the
proof envelope to cover the finite returned packet and use the same copy path. -/
theorem receive_stops {a : Input} {w : Window} (fr : Frame a w)
    {v : Candidate a.B} {m₀ : Memory} (save : m₀ (gap a w) = (child a w).ptr)
    (t : State) (ret : Returned (request a) w (child a w) (wordsV v.val) m₀ t.mem)
    (live : t.halted = false) :
    ∃ law, StopsWithin ctl (lowered receiveSmallSolver) t law (receiveCost a) := by
  classical
  let exec : Window := {w with width := (wordsV v.val).toFinset.sup bits}
  have width (z : ℤ) (hz : z ∈ wordsV v.val) : bits z ≤ (exec.env 0).width := by
    have word : bits z ≤ (wordsV v.val).toFinset.sup bits :=
      Finset.le_sup (f := bits) (List.mem_toFinset.mpr hz)
    exact word.trans (by dsimp only [exec,Window.env]; omega)
  obtain ⟨_,path,_,_⟩ := receive_path (exec := exec) fr rfl save ret width
  obtain ⟨_,_,h⟩ := Calls.Steps.stops path t rfl live
  exact ⟨_,h⟩

end LinftySVP.Layered.Main.Impl.Dispatch
