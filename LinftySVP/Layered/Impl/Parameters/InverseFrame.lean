import LinftySVP.Layered.Impl.Parameters.InverseMatrix

/-! Keep the original packet length live across the determinant buffers.
The return serializer consumes that same cell when shifting the basis. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.InverseMatrix
open Algorithm Structured Model Kit Leaf Prime.Prepare
open InverseInput (workspace spill output)
open private buffer_path from LinftySVP.Layered.Impl.Parameters.InverseMatrix

theorem path_with_header (a : Input) {w : Window} {m : Memory} (fit : stdWidth a ≤ w.width)
    (space : output w a.n+2*(a.n*a.n) ≤ w.hi) (data : PacketData w (wordsB a.B) m) :
    ∃ u k, Steps w code m u k ∧ k ≤ fuel a.n a.S ∧ SameOutside (footprint w) m u ∧
      u w.ptr = (wordsB a.B).length ∧ Result a w u := by
  let x := workspace w a.n space
  have lo := w.above
  have before : spill w a.n < w.hi := by unfold output at space; omega
  obtain ⟨v,prepared,pf,ready⟩ := InverseInput.path a data fit before
  obtain ⟨s,i,setup,ib,sf,entry⟩ := buffer_path a x rfl rfl rfl ready fit
  obtain ⟨u,j,ran,jb,uf,out⟩ := InverseTable.path x entry (Parameters.InverseBounds.ready a fit).1 a.valid.1
  have interim : SameOutside (writes w a.n) v u := by
    apply (sf.mono ?_).trans (uf.mono ?_)
    all_goals intro r hr
    all_goals simp only [writes,InverseTable.writes,cellRange,x,workspace,output,Nat.mul_zero,Nat.add_zero,
      Finset.mem_union,Finset.mem_Ico] at hr ⊢
    all_goals rcases hr with h|h
    all_goals first | exact Or.inl h | (right; omega)
  have all := pf.union_trans interim
  have legal : InverseInput.changes w a.n ∪ writes w a.n ⊆ footprint w := by
    intro t ht
    simp only [InverseInput.changes,writes,footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_Icc,
      Finset.mem_range,Finset.mem_singleton] at ht ⊢
    unfold spill at *
    omega
  have earlier (t : ℕ) (low : w.ptr ≤ t) (endAt : t < spill w a.n) :
      u t = m t := all t (by simp [InverseInput.changes,writes]; omega)
  have len := ExactSmall.Clear.size_words a.B
  refine ⟨_,_,prepared.seq (setup.seq ran),by unfold fuel; omega,all.mono legal,
    (earlier _ le_rfl (by unfold spill; omega)).trans data.head,?_,
    (interim _ (by simp [writes,spill]; omega)).trans ready.saved,out⟩
  intro k hk
  exact (earlier _ (by omega) (by unfold spill; omega)).trans (data.word k hk)

end LinftySVP.Layered.Main.Impl.Parameters.InverseMatrix
