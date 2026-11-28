import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Stash

/-! # Staging the update packet with the six stashed descriptor words -/

namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Terminal.Packet (Stored)
open Main.Impl.Terminal (prepareReportUpdate)

def prepareFrame (c : Window) (n : ℕ) : Finset ℕ :=
  Main.Impl.Terminal.Update.prepareWrites c n ∪ Finset.Ico 228 238 ∪ {c.ptr,257} ∪
    Finset.Ico (c.ptr+n+1) (c.ptr+n+7)

theorem prepareFrame_sub {w c : Window} {n : ℕ} (gap : w.ptr < c.ptr-1) (fit : c.ptr+n+7 ≤ w.hi) :
    prepareFrame c n ⊆ footprint w := by
  intro i hi
  simp [prepareFrame,Main.Impl.Terminal.Update.prepareWrites,Main.Impl.Terminal.Update.headerWrites,
    Main.Impl.Leaf.Copy.writes,Main.Impl.Leaf.Copy.bankWrites,Finset.mem_Ico] at hi
  simp [footprint]; omega

theorem prepareFrame_out {w c : Window} {n i : ℕ} (lo : w.ptr ≤ i) (lt : i < c.ptr-1) :
    i ∉ prepareFrame c n := by
  have high := w.above
  simp [prepareFrame,Main.Impl.Terminal.Update.prepareWrites,Main.Impl.Terminal.Update.headerWrites,
    Main.Impl.Leaf.Copy.writes,Main.Impl.Leaf.Copy.bankWrites,Finset.mem_Ico]
  omega

theorem prepare_update_path {P : Prices} {a : Input} {w c : Window} {m : Memory} {src : ℕ}
    {xs : List ℤ}
    (hiG : w.hi ≤ (P.window a).hi) (wdG : w.width ≤ (P.window a).width)
    (stashG : w.hi+6 ≤ (P.window a).hi)
    (base : m 0 = w.ptr) (br : m 1 = 257) (top : m 2 = w.hi) (child : m 7 = c.ptr)
    (source : m 16 = src) (count : m 18 = xs.length)
    (low : w.ptr < src) (gap : src+xs.length ≤ c.ptr-1) (atTop : c.hi = w.hi)
    (room : c.ptr+xs.length+7 ≤ c.hi) (data : Stored m src xs)
    (width : ∀ v ∈ xs, bits v ≤ (w.env 0).width)
    (stash : Stored m w.hi (P.handle a)) :
    ∃ u, Steps (P.window a) prepareUpdate m u (8*xs.length+12+(15+(20+0))) ∧
      SameOutside (prepareFrame c xs.length) m u ∧
      Main.Impl.Terminal.Update.Staged w c (xs ++ P.handle a) u := by
  have high := w.above
  have hl6 : (P.handle a).length = 6 := rfl
  obtain ⟨t,p1,f1,st⟩ := Main.Impl.Terminal.Update.prepare_path base br top child source count low gap
    atTop (by omega) data width
  have out1 (i : ℕ) (h : c.hi ≤ i ∨ i = 2 ∨ i = 0 ∨ i = 1 ∨ i = 7) : t i = m i := by
    apply f1
    simp [Main.Impl.Terminal.Update.prepareWrites,Main.Impl.Terminal.Update.headerWrites,
      Main.Impl.Leaf.Copy.writes,Main.Impl.Leaf.Copy.bankWrites,Finset.mem_Ico]
    omega
  have t2 : t 2 = (w.hi : ℤ) := (out1 2 (by omega)).trans top
  have tstash : Stored t w.hi (P.handle a) := fun i h =>
    (out1 _ (by omega)).trans (stash i h)
  obtain ⟨u1,p2,f2,regs⟩ := fetch_path (p := P) (by omega) stashG t2 tstash
  have dat := st.data
  have upd (i : ℕ) (hi : i ≠ 0) : (t.update 0 c.ptr) i = t i := by
    rw [Finsupp.update_apply, if_neg hi]
  have keep2 (i : ℕ) (h : i < 229 ∨ 238 ≤ i) : u1 i = t i := f2 i (by simp [Finset.mem_Ico]; omega)
  have hd : u1 c.ptr = (xs.length : ℤ) := (keep2 _ (by omega)).trans ((upd _ (by omega)).symm.trans dat.head)
  have bk : u1 257 = ((c.ptr+xs.length+1 : ℕ) : ℤ) := (keep2 _ (by omega)).trans ((upd _ (by omega)).symm.trans dat.brk)
  have b1 : u1 1 = 257 := (keep2 _ (by omega)).trans ((upd _ (by omega)).symm.trans dat.brkReg)
  have b7 : u1 7 = (c.ptr : ℤ) := (keep2 _ (by omega)).trans st.child
  have wd : Stored u1 (c.ptr+1) xs := fun i h => (keep2 _ (by omega)).trans
    ((upd _ (by omega)).symm.trans (by simpa [Nat.add_assoc] using dat.word i h))
  obtain ⟨u,p3,f3,head,brk,words⟩ := append_handle_path (p := P) (a := a) (7 : Fin 256)
    (by decide) (by omega) (by omega) b7 b1 hd bk wd regs
  have path : Steps (P.window a) prepareUpdate m u (8*xs.length+12+(15+(20+0))) :=
    (enlarge hiG wdG p1).seq (p2.seq (p3.seq (Steps.skip _ _)))
  have frame : SameOutside (prepareFrame c xs.length) m u := by
    refine ((f1.union_trans f2).union_trans f3).mono ?_
    intro i hi
    by_cases hp : i ∈ Main.Impl.Terminal.Update.prepareWrites c xs.length
    · simp [prepareFrame, hp]
    · simp only [prepareFrame,appendWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_Ico,hp,false_or] at hi ⊢
      omega
  have keep3 (i : ℕ) (h : i ∉ appendWrites c.ptr xs.length) := f3 i h
  have zero : u 0 = w.ptr := (keep3 0 (by simp [appendWrites,Finset.mem_Ico]; omega)).trans
    ((keep2 _ (by omega)).trans st.parent)
  have r1 : u 1 = 257 := (keep3 1 (by simp [appendWrites,Finset.mem_Ico]; omega)).trans b1
  have r2 : u 2 = (c.hi : ℤ) := (keep3 2 (by simp [appendWrites,Finset.mem_Ico]; omega)).trans
    ((keep2 _ (by omega)).trans (by rw [t2, atTop]))
  refine ⟨u,path,frame,⟨zero,(keep3 7 (by simp [appendWrites,Finset.mem_Ico]; omega)).trans b7,
    (keep3 8 (by simp [appendWrites,Finset.mem_Ico]; omega)).trans ((keep2 _ (by omega)).trans st.zero),
    (keep3 _ (by simp [appendWrites,Finset.mem_Ico]; omega)).trans ((keep2 _ (by omega)).trans st.link),
    ⟨by simp,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [Finsupp.update_apply, if_neg (by decide)]; exact r1
  · rw [Finsupp.update_apply, if_neg (by decide)]; exact r2
  · rw [Finsupp.update_apply, if_neg (by omega), brk]; simp [hl6]; omega
  · simp [hl6]; omega
  · rw [Finsupp.update_apply, if_neg (by omega), head]; simp [hl6]
  · intro i hi
    rw [Finsupp.update_apply, if_neg (by omega)]
    simpa [Nat.add_assoc] using words i hi

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
