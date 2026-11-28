import LinftySVP.Layered.Impl.Merge.Control
import LinftySVP.Layered.Impl.Merge.Costs

/-! All normal successors of a real report. Moving to another row charges
exactly the consumed left suffix; another ID in the same row spends no row credit. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Cursor
open Algorithm Structured Kit Model Schedule
open Machine (Reg)

def leftAfter {A : Instance} (c : Schedule.Cursor A) :=
  if c.rank+1 < (A.idsFor c.x).length then c.tail.length+1 else (rest A c.tail).length

def Future (A : Instance) (ps : List (Pair A)) (left : ℕ) (acc : List (Vec A.n)) (money : ℕ) (m : Memory) : Prop :=
  (Closed A acc none m ∧ ps=[]) ∨ ∃ d : Schedule.Cursor A, Ready A d acc money m ∧ d.suffix=ps ∧ d.tail.length+1=left

theorem future_control {A ps left acc money m} (h : Future A ps left acc money m) : Future A ps left acc money (m.update ctl 1) := by
  rcases h with ⟨cl,ps⟩|⟨d,hd,ds,dl⟩
  · exact .inl ⟨closed_control cl,ps⟩
  · exact .inr ⟨d,ready_control hd,ds,dl⟩

theorem leftAfter_le {A : Instance} (c : Schedule.Cursor A) : leftAfter c ≤ c.tail.length+1 := by
  unfold leftAfter; split
  · rfl
  · have h := congrArg List.length (partition A c.tail); rw [List.length_append] at h; omega

private theorem limits {A : Instance} {red} (c : Schedule.Cursor A) (call : A.callable red) (sz : A.size)
    {m : Memory} (h : Bank.Live A m) :
    (A.idsFor c.x).length ≤ A.w.hi ∧ c.tail.length+1 ≤ A.w.hi ∧ c.leftAddress+2*A.n ≤ A.w.hi := by
  obtain ⟨_,_,lr,_,_,arena,_⟩ := A.split sz (A.req.listsFit_of_domain red call.1).2
  have nr : A.Y.length ≤ A.w.hi := (Nat.le_add_left _ A.ids).trans (show A.ids+A.ys.length ≤ _ from arena.2.2.2.1)
  have left : c.tail.length+1 ≤ A.xs.length := by rw [c.split]; simp
  have pos : 1 ≤ A.n := A.a.valid.1
  have limit := Nat.le_mul_of_pos_left A.xs.length (show 0 < 2*A.n by omega)
  have upper : A.right+A.ys.length*(2*A.n) ≤ A.w.hi := arena.2.2.2.2.1
  exact ⟨(Search.InternalWork.queryIds_nodup A.Y (ternary A.R.value) c.x).length_le_card.trans (by simpa using nr),
    by omega,(room c).2.1.trans h.packet.room⟩

private theorem next_rank (m : Memory) (rank : ℕ) (inRank : m 69 = rank) (one : m 13 = 1) :
    (evalBlock Next.advance (evalBlock Next.count (evalBlock Next.head m))) 69 = (rank+1 : ℕ) := by
  simp [Next.advance,Next.count,Next.head,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,inRank,one]

theorem advance {A : Instance} {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A)
    {acc money m} (h : Carry A acc money m) (q : Row A c m) :
    ∃ z k, Steps A.w Machine.next m z k ∧
      k ≤ 24+Costs.row A*(c.tail.length+1-leftAfter c) ∧ SameOutside StartBank.writes m z ∧
      Future A c.pending (leftAfter c) acc money z := by
  obtain ⟨fit,bound,space⟩ := limits c call sz h.live
  have rm : 256 < A.w.hi := by have := h.live.packet.room; have := A.w.above; omega
  have zero := h.live.pins 12 (by decide)
  have one := h.live.pins 13 (by decide)
  by_cases more : c.rank+1 < (A.idsFor c.x).length
  · obtain ⟨z,path,f,on,_,rank⟩ := Next.same_row m c.rank _ h.status zero one h.phase q.rank q.reports more fit rm
    let D : Finset ℕ := {4,5,24,69,ctl}
    have wc := move_carry h f (by decide) (by decide) (by
      intro r hr mem
      have subset : (Machine.savedRegs.map Fin.val).toFinset ∩ D ⊆ {69} := by decide
      have nr := Finset.mem_singleton.mp (subset (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),mem⟩))
      rw [nr,rank]; exact Rank.address_word A.w (more.le.trans fit))
      ((f 44 (by decide)).trans h.money) ((f 63 (by decide)).trans h.len)
      ((f 65 (by decide)).trans h.phase) ((f 66 (by decide)).trans h.status)
    have cursor : Row A (c.advance more) z := ⟨(f 55 (by decide)).trans q.left,(f 56 (by decide)).trans q.leftCount,
      (f 67 (by decide)).trans q.key,(f 68 (by decide)).trans q.reports,rank⟩
    exact ⟨_,_,path,by omega,f.mono (by decide),.inr ⟨_,⟨wc,cursor,on⟩,c.advance_pending more,by simp [leftAfter,more,Schedule.Cursor.advance]⟩⟩
  · have last : c.rank+1 = (A.idsFor c.x).length := by have := c.valid; omega
    have top := last.symm ▸ fit
    let D : Finset ℕ := {4,5,24,69,55,56}
    let u := evalBlock Next.advance (evalBlock Next.count (evalBlock Next.head m))
    obtain ⟨f,ptr,len,five,step⟩ := Next.row_end m c.rank c.leftAddress (2*A.n) c.tail.length h.status zero one h.phase
      q.rank (last.symm ▸ q.reports) q.leftCount q.left (h.live.pins 41 (by decide)) top bound space rm
    have ready : Carry A acc money u := move_carry h f (by decide) (by decide) (by
      intro r hr mem
      have subset : (Machine.savedRegs.map Fin.val).toFinset ∩ D ⊆ {55,56,69} := by decide
      have nr := subset (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),mem⟩)
      simp only [Finset.mem_insert,Finset.mem_singleton] at nr
      rcases nr with e|e|e
      · rw [e,ptr]; exact Rank.address_word A.w space
      · rw [e,len]; exact Rank.address_word A.w (by omega)
      · rw [e,(next_rank m c.rank q.rank one)]; exact Rank.address_word A.w top)
      ((f 44 (by decide)).trans h.money) ((f 63 (by decide)).trans h.len)
      ((f 65 (by decide)).trans h.phase) ((f 66 (by decide)).trans h.status)
    have split : A.xs=(c.before++[c.x])++c.tail := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using c.split
    have left : u 55 = (A.left+2*A.n*(c.before++[c.x]).length:ℕ) := by
      simpa only [Schedule.Cursor.leftAddress,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_succ,Nat.add_assoc] using ptr
    obtain ⟨v,k,run,kc,g,result⟩ := seek A _ _ acc money split call sz u ready left len five
    have future : Future A c.pending (leftAfter c) acc money v := by
      rw [c.last_pending last,leftAfter,if_neg more]
      exact result
    have fr := (f.mono (show D ⊆ StartBank.writes by decide)).trans (g.mono (show insert 69 Seek.writes ⊆ StartBank.writes by decide))
    have ctlmem : ctl ∈ StartBank.writes := by decide
    have short : (rest A c.tail).length ≤ c.tail.length := by
      have p := congrArg List.length (partition A c.tail); rw [List.length_append] at p; omega
    refine ⟨_,_,step _ k run,?_,((fr.update ctlmem 1).update ctlmem 1).update ctlmem 1,
      future_control (future_control (future_control future))⟩
    rw [leftAfter,if_neg more,show c.tail.length+1-(rest A c.tail).length = c.tail.length-(rest A c.tail).length+1 by omega]
    unfold Costs.row; omega

theorem halt {A : Instance} {acc m} (e : Stop) (data : Bank.Live A m) (out : Buffer.Stored A acc m)
    (count : m 63 = (acc.length:ℤ)) (status : m 66 = -((e.ctorIdx+1:ℕ):ℤ)) :
    ∃ z, Steps A.w Machine.next m z 4 ∧ SameOutside StartBank.writes m z ∧ Closed A acc (some e) z := by
  have rm : 256 < A.w.hi := by have := data.packet.room; have := A.w.above; omega
  have width : bits (-((e.ctorIdx+1:ℕ):ℤ)) ≤ (A.w.env 0).width := status ▸ data.widths 66 (by decide)
  obtain ⟨p,f,off,done⟩ := Next.stop m _ status (data.pins 12 (by decide)) (by omega) rm width
  have small : _ ⊆ StartBank.writes := (by decide : ({4,5,24}:Finset ℕ) ⊆ StartBank.writes)
  exact ⟨_,p,f.mono small,⟨StartBank.packet data.packet (f.mono small),Bank.pins_keep data.pins f (by decide),
    same_output f small out,(f 63 (by decide)).trans count,off,done,(f 66 (by decide)).trans status⟩⟩

end LinftySVP.Layered.Main.Impl.Merge.Cursor
