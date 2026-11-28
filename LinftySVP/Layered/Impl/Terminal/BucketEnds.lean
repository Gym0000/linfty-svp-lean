import LinftySVP.Layered.Impl.Terminal.Scatter

/-! The inclusive scan of raw counts produces the exclusive end pointer
which the reverse scatter decrements before every write. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Stable.Ends
open Algorithm Structured Kit ReduceBasis

def ops : Ops := [.load 154 142,.add 153 153 154,.store 152 153,.add 142 142 Machine.one,.add 152 152 Machine.one]
def body : Text := .seq (block ops) (.atom (.sub 143 143 Machine.one))
def bank : Finset ℕ := {142,143,152,153,154,ctl}
def writes (dst n : ℕ) := bank ∪ Finset.Ico dst (dst+n)

private def trace (src dst old delta : ℕ) : List Merge.Words.Instruction :=
  [.load 154 142 src delta,.add 153 153 154 old delta,.store 152 153 dst (old+delta),
   .add 142 142 241 src 1,.add 152 152 241 dst 1]

structure Cursor (m : Memory) (src dst left acc : ℕ) : Prop where
  srcPtr : m 142 = src
  dstPtr : m 152 = dst
  left : m 143 = left
  acc : m 153 = acc
  one : m 241 = 1


local macro "end_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [trace,Merge.Words.valid,Merge.Words.replay,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,
    bank,show ctl=256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | rfl | assumption) | skip))

private theorem cell {w : Window} {m : Memory} {src dst k acc delta : ℕ} (cur : Cursor m src dst (k+1) acc)
    (source : m src = delta) (lo : 257 < src) (apart : src < dst) (room : dst < w.hi)
    (remaining : k+1 ≤ w.hi) (sum : acc+delta ≤ w.hi) :
    ∃ v, Steps w body m v 6 ∧ SameOutside (insert dst bank) m v ∧ Cursor v (src+1) (dst+1) k (acc+delta) ∧
      v dst = ((acc+delta : ℕ) : ℤ) := by
  obtain ⟨p,q,c,old,one⟩ := cur
  have good : Merge.Words.valid w (insert dst bank) (trace src dst acc delta) m := by end_trace
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) good
  change safeBlock w ops m at safe
  change writesIn (insert dst bank) ops m at touch
  let u := evalBlock ops m
  change u = Merge.Words.replay (trace src dst acc delta) m at eqn
  have count : u 143 = ((k+1 : ℕ) : ℤ) := by rw [eqn]; end_trace
  have lit : u 241 = 1 := by rw [eqn]; end_trace
  have kw : bits ((k : ℤ)+1) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w remaining
  have ow : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  let v := u.update 143 k
  have dec : Steps w (.atom (.sub 143 143 Machine.one)) u v 1 := by
    simpa [v,Machine.one,Named.Op.lower,Main.bank,Op.eval,count,lit] using
      Steps.atom (w := w) (m := u) (.sub (143 : Fin 256) 143 Machine.one) (by intro r h; cases h) (by
        simp [safeOp,Machine.one,Named.Op.lower,Main.bank,Op.instruction,memoryAddresses,operands,count,lit,kw,ow]; omega)
  refine ⟨v,(Steps.block _ safe).seq dec,(evalBlock_frame touch).update (by simp [bank]) _,?_,?_⟩
  · constructor <;> dsimp only [v] <;> rw [eqn] <;> end_trace
  · dsimp only [v]; rw [eqn]; end_trace

private def Inv {α : Type} (key : α → ℕ) (xs : List α) (src dst n left : ℕ) (m : Memory) :=
  ∃ i, i+left=n ∧ Cursor m (src+i) (dst+i) left (start key xs i) ∧
    (∀ j < n, m (src+j) = ((bucket key xs j).length : ℤ)) ∧
    ∀ j < i, m (dst+j) = (start key xs (j+1) : ℤ)

theorem path {α : Type} (key : α → ℕ) (xs : List α) {w : Window} {m : Memory} {src dst n : ℕ}
    (srcHi : 257 < src) (separate : src+n ≤ dst) (room : dst+n ≤ w.hi)
    (size : xs.length ≤ w.hi) (cur : Cursor m src dst n 0)
    (counts : ∀ j < n, m (src+j) = ((bucket key xs j).length : ℤ)) :
    ∃ u k, Steps w (Machine.counted 143 (block ops)) m u k ∧ k ≤ 9*n+3 ∧
      SameOutside (writes dst n) m u ∧ ∀ j < n, u (dst+j) =
        ((start key xs j+(bucket key xs j).length : ℕ) : ℤ) := by
  let I := Inv key xs src dst n
  have init : I n m := ⟨0,by omega,by simpa using cur,counts,by intros; omega⟩
  have guard {k v} (h : I k v) : v 143 = (k : ℤ) := h.choose_spec.2.1.left
  have width {k v} (h : I k v) : bits (v 143) ≤ (w.env 0).width :=
    guard h ▸ Merge.Rank.address_word w (by obtain ⟨i,eq,_⟩ := h; omega)
  have control {k v} (h : I k v) : I k (v.update ctl 1) := by
    obtain ⟨i,total,c,rd,wr⟩ := h
    have keep (a : ℕ) (ne : a ≠ 256) : (v.update ctl 1) a = v a := by simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
    exact ⟨i,total,⟨(keep 142 (by decide)).trans c.srcPtr,(keep 152 (by decide)).trans c.dstPtr,
      (keep 143 (by decide)).trans c.left,(keep 153 (by decide)).trans c.acc,(keep 241 (by decide)).trans c.one⟩,
      fun j hj => (keep _ (by omega)).trans (rd j hj),fun j hj => (keep _ (by omega)).trans (wr j hj)⟩
  have step {k v} (h : I (k+1) v) : ∃ t j, Steps w body v t j ∧ j ≤ 6 ∧ SameOutside (writes dst n) v t ∧ I k t := by
    obtain ⟨i,tot,c,rd,wr⟩ := h
    have ix : i < n := by omega
    obtain ⟨t,run,same,next,out⟩ := cell (w := w) c (rd i ix) (by omega) (by omega) (by omega) (by omega)
      ((end_le key xs i).trans size)
    have put : dst+i ∈ writes dst n := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have localSet : insert (dst+i) bank ⊆ writes dst n :=
      Finset.insert_subset put Finset.subset_union_left
    have stay (a : ℕ) (ha : 256 < a) (ne : a ≠ dst+i) := same a (by simp [bank,show ctl=256 by rfl,ne]; omega)
    refine ⟨t,6,run,le_rfl,same.mono localSet,i+1,by omega,?_,
      fun j hj => (stay _ (by omega) (by omega)).trans (rd j hj),?_⟩
    · simpa [start_succ,Nat.add_assoc] using next
    · intro j hj
      by_cases eqn : j=i
      · subst j; simpa only [start_succ] using out
      · exact (stay _ (by omega) (by omega)).trans (wr j (by omega))
  obtain ⟨u,k,run,cost,frame,i,tot,_,_,out⟩ := countDown (counter := (143 : Fin 256)) I 6
    (show ctl < w.hi by change 256 < _; omega) (Finset.mem_union_left _ (by simp [bank]))
    guard width control step init
  exact ⟨u,k,run,cost,frame,fun j hj => by rw [← start_succ]; exact out j (by omega)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Stable.Ends
