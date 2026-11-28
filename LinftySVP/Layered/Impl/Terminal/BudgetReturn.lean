import LinftySVP.Layered.Impl.Terminal.Budget

/-! The two returns from C11. A failure consumes only the signed tag. On both
paths the caller recovers the incumbent pointer and stores the new work balance. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Budget
open Algorithm Structured Model Kit

def flag (left fee : ℕ) : ℤ := if fee ≤ left then 1 else 0
def status (left fee : ℕ) : ℤ := if fee ≤ left then 0 else -5

structure ReturnInput (w c : Window) (len src size left fee : ℕ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  header : m w.ptr = (len : ℤ)
  child : m (w.ptr+len+1) = c.ptr
  incumbent : m (w.ptr+len+2) = (src : ℤ)
  count : m (w.ptr+len+3) = (size : ℤ)
  tag : m (c.ptr+1) = status left fee
  remainder : fee ≤ left → m (c.ptr+2) = ((left-fee : ℕ) : ℤ)

def selectReply : Text := .ifPos 26 .skip (block remainderOps)

private theorem select_path {w c : Window} {m : Memory} {src size left fee : ℕ}
    (h : Restored src size (status left fee) m) (child : m 7 = c.ptr)
    (read : fee ≤ left → m (c.ptr+2) = ((left-fee : ℕ) : ℤ)) (room : c.ptr+2 < w.hi)
    (wide : bits ((left-fee : ℕ) : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w selectReply m u k ∧ k ≤ 7 ∧
      SameOutside ({3,12,13,44,ctl} : Finset ℕ) m u ∧
      u 3 = flag left fee ∧ u 44 = ((left-fee : ℕ) : ℤ) := by
  have high := c.above
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  by_cases yes : fee ≤ left
  · have zero : m 26 = 0 := by simpa [status,yes] using h.stop
    obtain ⟨rem,frame,r,live⟩ := load_remainder child (read yes) room wide
    have no := Steps.ifFalse (a := .skip) (r := (26 : Fin 256)) (by simp [zero])
      reg (by change bits (m 26) ≤ _; rw [zero]; exact Nat.zero_le _) rem
    refine ⟨_,_,no,le_rfl,(frame.mono (by decide)).update (by simp) 1,?_,?_⟩
    · simpa [flag,yes,show ctl = 256 by rfl,Finsupp.update_apply] using live
    · simpa [show ctl = 256 by rfl,Finsupp.update_apply] using r
  · have pos : m 26 = 5 := by simpa [status,yes] using h.stop
    have width : bits (m 26) ≤ (w.env 0).width := by
      rw [pos]; exact Leaf.address_word (w := w) (show 5 ≤ w.hi by omega)
    exact ⟨m,1,Steps.ifTrue (r := (26 : Fin 256)) (by change 0 < m 26; omega) reg width
      (Steps.skip w m),by decide,SameOutside.refl _ _,by simpa [flag,yes] using h.live,
      by simpa [Nat.sub_eq_zero_of_le (by omega : left ≤ fee)] using h.rest⟩

private theorem save_path {w : Window} {m : Memory} {len rest : ℕ} (base : m 0 = w.ptr)
    (head : m w.ptr = (len : ℤ)) (src : m 44 = (rest : ℤ)) (room : w.ptr+len+4 < w.hi)
    (wide : bits (rest : ℤ) ≤ (w.env 0).width) :
    let t := evalBlock saveOps m
    Steps w (block saveOps) m t 5 ∧ SameOutside ({12,13,w.ptr+len+4} : Finset ℕ) m t ∧
      t (w.ptr+len+4) = (rest : ℤ) := by
  have high := w.above
  have pw : addressBits w.ptr ≤ (w.env 0).width := Leaf.address_word (w := w) (by omega)
  have lw : addressBits len ≤ (w.env 0).width := Leaf.address_word (w := w) (by omega)
  have four : bits 4 ≤ (w.env 0).width := Leaf.address_word (w := w) (show 4 ≤ w.hi by omega)
  have sum : bits ((w.ptr : ℤ)+len) ≤ (w.env 0).width := by
    simpa using Leaf.address_word (w := w) (show w.ptr+len ≤ w.hi by omega)
  have addr : bits ((w.ptr : ℤ)+len+4) ≤ (w.env 0).width := by
    simpa using Leaf.address_word (w := w) room.le
  have index : ((w.ptr : ℤ)+len+4).toNat = w.ptr+len+4 := by omega
  have safe : safeBlock w saveOps m := by
    simp [saveOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,memoryAddresses,operands,base,head,src,pw,lw,four,sum,addr,index]
    change addressBits rest ≤ (w.env 0).width at wide
    omega
  have touch : writesIn ({12,13,w.ptr+len+4} : Finset ℕ) saveOps m := by
    simp [saveOps,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,
      Finsupp.update_apply,base,head,index]
  exact ⟨Steps.block _ safe,evalBlock_frame touch,by
    simp [saveOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,head,src,index]⟩

set_option maxRecDepth 4096 in
theorem receive_path {w c : Window} {m : Memory} {len src size left fee : ℕ}
    (h : ReturnInput w c len src size left fee m)
    (gap : w.ptr+len+4 < c.ptr) (room : c.ptr+2 < w.hi)
    (incWord : bits (src : ℤ) ≤ (w.env 0).width) (sizeWord : bits (size : ℤ) ≤ (w.env 0).width)
    (leftWord : bits (left : ℤ) ≤ (w.env 0).width) :
    ∃ t k, Steps w receiveReportBudget m t k ∧ k ≤ Leaf.receiveCost+20 ∧
      SameOutside (insert (w.ptr+len+4) bankWrites) m t ∧
      t 16 = src ∧ t 18 = size ∧ t 25 = status left fee ∧ t 3 = flag left fee ∧
      t (w.ptr+len+4) = ((left-fee : ℕ) : ℤ) := by
  have high := w.above
  have tagWord : bits (status left fee) ≤ (w.env 0).width := by
    unfold status
    split
    · exact Nat.zero_le _
    · exact Leaf.address_word (w := w) (show 5 ≤ w.hi by omega)
  have restWord := (cast_bits_le (Nat.sub_le left fee)).trans leftWord
  obtain ⟨u,restore,uf,info⟩ := Leaf.receive_path (by omega) (by omega) h.base h.header h.child
    h.incumbent h.count h.tag incWord sizeWord tagWord
  obtain ⟨reset,vf,ready⟩ := resume info (by (change 256 < w.hi; omega)) incWord sizeWord tagWord
  let v := evalBlock resumeOps u
  have vf7 : v 7 = c.ptr := by
    simpa [v,resumeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using info.child
  have before : SameOutside bankWrites m v :=
    (uf.mono (by decide : Leaf.receiveWrites ⊆ bankWrites)).trans vf
  have read (hfee : fee ≤ left) : v (c.ptr+2) = ((left-fee : ℕ) : ℤ) :=
    (before _ (bankLow (by omega))).trans (h.remainder hfee)
  obtain ⟨y,k,pick,hk,yf,live,balance⟩ := select_path ready vf7 read room restWord
  have norm : SameOutside bankWrites m y := before.trans (yf.mono (by decide))
  have y0 := (norm 0 (by decide)).trans h.base
  have yh := (norm _ (bankLow (by omega))).trans h.header
  obtain ⟨store,sf,out⟩ := save_path y0 yh balance (by omega) restWord
  let t := evalBlock saveOps y
  have same (i : ℕ) (ii : i ≠ 12 ∧ i ≠ 13 ∧ i ≠ w.ptr+len+4) : t i = y i := sf i (by simp [ii])
  have keep (i : ℕ) (ni : i ∉ ({3,12,13,44,ctl} : Finset ℕ)) : y i = v i := yf i ni
  have ww : ({12,13,w.ptr+len+4} : Finset ℕ) ⊆ insert (w.ptr+len+4) bankWrites := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact Finset.mem_insert_of_mem (by decide)
    · exact Finset.mem_insert_of_mem (by decide)
    · exact Finset.mem_insert_self ..
  refine ⟨t,_,restore.seq (reset.seq (pick.seq store)),by omega,
    (norm.mono (Finset.subset_insert ..)).trans (sf.mono ww),
    (same 16 (by omega)).trans ((keep 16 (by decide)).trans ready.incumbent),
    (same 18 (by omega)).trans ((keep 18 (by decide)).trans ready.words),
    (same 25 (by omega)).trans ((keep 25 (by decide)).trans ready.status),
    (same 3 (by omega)).trans live,out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Budget
