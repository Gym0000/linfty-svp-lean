import LinftySVP.Layered.Enumeration.Impl.Radix.IndexStore
import LinftySVP.Layered.Enumeration.Impl.Radix.Budget

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input ctl)
open Main.Impl.Kit
open Main.Impl.Terminal.Directory.Sort (Pairs)
open Search.Terminal.Radix (Record)

private theorem index_out_before {p : Prices} {a : Input} {i stop r : ℕ}
    (hi : 256 < r) (lo : r < bufferA p a+2*i) : r ∉ indexWrites p a i stop := by
  simp only [indexWrites,indexRegs,Finset.mem_union,Finset.mem_Ico,Finset.mem_range,
    Finset.mem_insert,Finset.mem_singleton]; omega

private theorem index_ctrl {p : Prices} {a : Input} {i stop : ℕ} : ctl ∈ indexWrites p a i stop :=
  Finset.mem_union_left _ (by decide)

theorem index_loop {p : Prices} {a : Input} {j : Journal a.n} {m : Memory} {i left : ℕ}
    (lg : LogData p a j m) (c : IndexCursor p a j i m) (rem : i+left = liveCount j) :
    ∃ u k, Steps (p.window a) (.whilePos 38 indexRecord) m u k ∧
      k ≤ (9*a.n+17)*left+3 ∧ SameOutside (indexWrites p a i (liveCount j)) m u ∧
      Pairs u (bufferA p a+2*i) ((records p a j).drop i) := by
  have ctlHi : ctl < (p.window a).hi := (by decide : 256 ≤ 264).trans_lt (window_low p a)
  have hiA : 264 < bufferA p a :=
    (log_low p a).trans_le ((Nat.le_add_right _ 4).trans ((log_index p a).trans (Nat.le_add_right ..)))
  have lgLo := log_low p a; have b := buffers_bounds p a
  induction left generalizing i m with
  | zero =>
    have eq : i = liveCount j := by simpa using rem
    have g : m 38 = 0 := by rw [c.left,eq,Nat.sub_self]; rfl
    have empty : (records p a j).drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using eq.ge)
    exact ⟨_,3,Steps.whileDone (r := 38) (by change ¬0 < m 38; rw [g]; decide) ctlHi (g.symm ▸ literal_width p a (i := 0) (by decide)),
      by simp,(SameOutside.refl _ _).update index_ctrl _,by rw [empty]; trivial⟩
  | succ left ih =>
    let ix : Fin (liveCount j) := ⟨i,(by omega)⟩
    obtain ⟨v,k,step,paid,keep,cur,data⟩ := index_step lg ix c
    let t := v.update ctl 1
    have kept : SameOutside (indexWrites p a i (i+1)) m t := keep.update index_ctrl _
    have next : IndexCursor p a j (i+1) t := cur.keep fun r hr => by
      simp only [t,Finsupp.update_apply,show ctl=256 by rfl,ite_eq_right (show r ≠ 256 by omega)]
    obtain ⟨u,j',run,bound,frame,tail⟩ := ih
      (lg.keep fun r hr h => kept r (index_out_before (by omega) (by omega))) next (by omega)
    have head' : Pairs u (bufferA p a+2*i) [indexRecordAt p a j ix] := data.keep fun r lo hr =>
      (frame r (index_out_before (by omega) (by simp only [List.length_cons,List.length_nil] at hr; omega))).trans
        (by simp only [t,Finsupp.update_apply,show ctl=256 by rfl,ite_eq_right (show r ≠ 256 by omega)])
    have last : Pairs u (bufferA p a+2*i) ((records p a j).drop i) := by
      have hi : i < (records p a j).length := by simpa only [records_length] using (by omega)
      rw [List.drop_eq_getElem_cons hi, show (records p a j)[i]'hi = indexRecordAt p a j ix by simp [records,ix]]
      exact Pairs.append head' ((show bufferA p a+2*i+2*[indexRecordAt p a j ix].length = bufferA p a+2*(i+1) by simp; omega).symm ▸ tail)
    have guard : m 38 = ((left+1 : ℕ) : ℤ) := by rw [c.left]; congr 1; omega
    exact ⟨u,_,Steps.whileMore (r := 38) (by change 0 < m 38; rw [guard]; omega) ctlHi
      (guard.symm ▸ slots_width p a (by have := lg.live_bounds.2; omega)) step run,
      by rw [Nat.mul_succ]; omega,
      (kept.mono (indexWrites_mono le_rfl (by omega))).trans (frame.mono (indexWrites_mono (Nat.le_succ i) le_rfl)),
      last⟩

theorem index_path (p : Prices) (a : Input) (j : Journal a.n) (m : Memory)
    (d : Descriptor p a m) (lg : LogData p a j m) :
    ∃ u k, Steps (p.window a) indexText m u k ∧
      k ≤ indexOps a.n (p.keyWidth a) (liveCount j) ∧
      SameOutside (sortFootprint p a) m u ∧ SortInput p a j u := by
  have base := log_low p a
  obtain ⟨read,fr,b⟩ := descriptor_path d
  obtain ⟨jr,jf,b1⟩ := journal_path b (lg.keep fun i hi _ => fr i (by simp; omega))
  obtain ⟨lay,lf,layout,b2,e2⟩ := layout_path b1
  have b3 := b1.keep fun i h => lf i (by simp; omega)
  obtain ⟨x,y,t,k₁,k₂,p1,pb,p2,cost,pf,keys⟩ :=
    power_path_pair layout b3.descriptor.two b3.descriptor.zero b3.descriptor.four b2 e2
  have b4 := b3.keep fun i hi => pf i (by simp; omega)
  have lay' := layout.keep fun i hi => pf i (by simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢; omega)
  obtain ⟨slots,sf,slot⟩ := sort_slots_path b4 lay' keys lg.live_bounds.2
  let h := evalBlock sortSlotOps t
  have lo : 264 < p.indexA a := base.trans_le ((Nat.le_add_right _ 4).trans (log_index p a))
  have stayLow (i : ℕ) (hi : i < 45 ∨ i = 244) : h i = t i := sf i (by
    simp only [slotWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; omega)
  have lay'' := lay'.keep fun i hi => stayLow i (by simp only [Finset.mem_insert,Finset.mem_singleton] at hi; omega)
  have ff : SameOutside (sortFootprint p a) m h :=
    ((fr.trans jf).mono ((by decide : Finset.range 25 ⊆ Finset.range 257).trans Finset.subset_union_left)).trans
      ((lf.mono ((by decide : ({25,26,27,40,41,244}:Finset ℕ) ⊆ Finset.range 257).trans Finset.subset_union_left)).trans
        ((pf.mono ((by decide : ({28,29,40,41,42,43,256}:Finset ℕ) ⊆ Finset.range 257).trans Finset.subset_union_left)).trans (sf.mono slot_sort)))
  have logKeeps {v : Memory} (f : SameOutside (sortFootprint p a) m v) : LogData p a j v :=
    lg.keep fun i hlo hhi => f i (by simp only [sortFootprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega)
  obtain ⟨start,ss,cur⟩ := cursor_start (b4.keep fun i hi => stayLow i (by omega))
    ⟨(stayLow 28 (by decide)).trans keys.shift,(stayLow 29 (by decide)).trans keys.radix,
      (stayLow 42 (by decide)).trans keys.high⟩ lay'' (logKeeps ff)
  have ss' : SameOutside (sortFootprint p a) h (evalBlock indexStartOps h) :=
    ss.mono ((by decide : ({34,36,37,38} : Finset ℕ) ⊆ Finset.range 257).trans Finset.subset_union_left)
  obtain ⟨out,k,run,bill,keep,pairs⟩ := index_loop (left := liveCount j) (logKeeps (ff.trans ss')) cur (Nat.zero_add _)
  have area := buffers_bounds p a
  have preserve (i : ℕ) (condition : (240 ≤ i ∧ i ≤ 244) ∨ (p.indexA a ≤ i ∧ i < p.indexA a+44)) : out i = h i :=
    (keep i (by simp only [indexWrites,indexRegs,Finset.mem_range,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]; omega)).trans
      (ss i (by simp; omega))
  exact ⟨out,_,read.seq (jr.seq (lay.seq (p1.seq (pb.seq (p2.seq (slots.seq (start.seq (run.seq (Steps.skip _ _))))))))),
    by unfold indexOps; omega,
    (ff.trans ss').trans (keep.mono (indexWrites_sort lg.live_bounds.2)),
    ⟨(preserve 244 (Or.inl (by decide))).trans lay''.frame,
      (preserve _ (Or.inr (by omega))).trans slot.source,(preserve _ (Or.inr (by omega))).trans slot.temp,
      (preserve _ (Or.inr (by omega))).trans slot.count,(preserve _ (Or.inr (by omega))).trans slot.mask,
      (preserve 240 (Or.inl (by decide))).trans slot.zero,(preserve 241 (Or.inl (by decide))).trans slot.one,
      (preserve 242 (Or.inl (by decide))).trans slot.two,by simpa using pairs⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
