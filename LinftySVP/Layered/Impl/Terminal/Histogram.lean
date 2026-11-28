import LinftySVP.Layered.Impl.Terminal.Scatter

/-! Count every right occurrence by its physical combined-ID mask. The input
rows are immutable and only the addressed histogram counter is incremented. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Stable.Histogram
open Algorithm Structured Kit ReduceBasis

def ops : Ops := Machine.idAt 148 146 144 ++
  [.add 149 147 148,.load 149 149,.add 149 141 149,.load 150 149,.add 150 150 Machine.one,
   .store 149 150,.add 144 144 Machine.one]
def regs : Finset ℕ := {144,148,149,150,235}
def writes (base cap : ℕ) := (insert 143 (insert ctl regs)) ∪ Finset.Ico base (base+cap)

structure Header {w N C s n} (a : Arena w N C s n) (counts : ℕ) (m : Memory) : Prop where
  base : m 141 = counts
  order : m 146 = a.records
  masks : m 147 = a.masks
  one : m 241 = 1
  two : m 242 = 2

private def trace {w N C s n} (a : Arena w N C s n) (base i old : ℕ) (id : Fin N) (key : Fin C) : List Merge.Words.Instruction :=
  let idx := s+i
  let adr := recordCell a i
  let rid := a.leftSize+id.val
  [.mul 235 144 242 idx 2,.add 235 146 235 a.records (idx*2),.add 235 235 241 (adr-1) 1,
   .load 148 235 adr rid,.add 149 147 148 a.masks rid,.load 149 149 (a.masks+rid) key.val,
   .add 149 141 149 base key.val,.load 150 149 (base+key.val) old,.add 150 150 241 old 1,
   .store 149 150 (base+key.val) (old+1),.add 144 144 241 idx 1]

local macro "hist_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [trace,recordCell,maskCell,Merge.Words.valid,Merge.Words.replay,
    Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply,regs, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | rfl | assumption) | skip))

theorem cell {w N C s n base i old} (a : Arena w N C s n) {m : Memory} (h : Header a base m)
    (id : Fin N) (key : Fin C) (ix : i < n) (bounded : old+1 ≤ w.hi)
    (lo : a.masks+a.leftSize+N ≤ base) (room : base+C ≤ w.hi)
    (index : m 144 = ((s+i : ℕ) : ℤ)) (row : m (recordCell a i) = ((a.leftSize+id.val : ℕ) : ℤ))
    (mask : m (maskCell a id) = (key.val : ℤ)) (prior : m (base+key.val) = (old : ℤ)) :
    let u := evalBlock ops m
    Steps w (block ops) m u 11 ∧ SameOutside (insert (base+key.val) regs) m u ∧
      u 144 = ((s+i+1 : ℕ) : ℤ) ∧ u (base+key.val) = ((old+1 : ℕ) : ℤ) := by
  have high := a.recordsHigh
  have r := a.recordEnd
  have hb := key.isLt
  have ib := id.isLt
  obtain ⟨ptr,order,keys,one,two⟩ := h
  unfold recordCell at row
  unfold maskCell at mask
  have ok : Merge.Words.valid w (insert (base+key.val) regs) (trace a base i old id key) m := by hist_words
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w ops m at safe
  change writesIn (insert (base+key.val) regs) ops m at touch
  change evalBlock ops m = Merge.Words.replay (trace a base i old id key) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;> rw [eqn] <;> hist_words

private def Inv {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length) (key : Fin N → Fin C)
    (base left : ℕ) (m : Memory) : Prop :=
  ∃ i, i+left=xs.length ∧ m 144 = ((s+i : ℕ) : ℤ) ∧ m 143 = (left : ℤ) ∧ Header a base m ∧
    InputRows xs a key m ∧ ∀ k : Fin C, m (base+k.val) = (rank (fun id => (key id).val) xs k.val i : ℤ)

private theorem low_row {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length) {base}
    (lo : a.masks+a.leftSize+N ≤ base) (i : Fin xs.length) :
    256 < recordCell a i.val ∧ recordCell a i.val < base := by
  have high := a.recordsHigh
  have cap := a.recordEnd
  have ix := i.isLt
  unfold recordCell; omega

private theorem low_mask {w N C s n} (a : Arena w N C s n) {base}
    (lo : a.masks+a.leftSize+N ≤ base) (id : Fin N) : 256 < maskCell a id ∧ maskCell a id < base := by
  have high := a.recordsHigh
  have cap := a.recordEnd
  have ix := id.isLt
  unfold maskCell; omega

theorem all_counts {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length) (key : Fin N → Fin C)
    {base : ℕ} {m : Memory} (lo : a.masks+a.leftSize+N ≤ base) (room : base+C ≤ w.hi)
    (reg : Header a base m) (rows : InputRows xs a key m) (pos : m 144 = (s : ℤ))
    (left : m 143 = (xs.length : ℤ)) (raw : ∀ k : Fin C, m (base+k.val) = 0) :
    ∃ u ticks, Steps w (Machine.counted 143 (block ops)) m u ticks ∧ ticks ≤ 15*xs.length+3 ∧
      SameOutside (writes base C) m u ∧
      ∀ k : Fin C, u (base+k.val) = ((bucket (fun id => (key id).val) xs k.val).length : ℤ) := by
  let digits := fun id => (key id).val
  let I := Inv xs a key base
  have low := a.recordsHigh
  have rs := a.recordEnd
  have ctlIn : ctl ∈ writes base C := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have init : I xs.length m := ⟨0,by omega,by simpa using pos,left,reg,rows,fun k => by simpa [rank,bucket] using raw k⟩
  have guard {k v} (h : I k v) : v 143 = (k : ℤ) := h.choose_spec.2.2.1
  have width {k v} (h : I k v) : bits (v 143) ≤ (w.env 0).width := guard h ▸ Merge.Rank.address_word w
    (by obtain ⟨i,eqn,_⟩ := h; omega)
  have changeRegs {v z : Memory} (h : Header a base v) (same : ∀ j ∈ ([141,146,147,241,242] : List ℕ), z j=v j) :
      Header a base z := ⟨(same 141 (by decide)).trans h.base,(same 146 (by decide)).trans h.order,
      (same 147 (by decide)).trans h.masks,(same 241 (by decide)).trans h.one,(same 242 (by decide)).trans h.two⟩
  have control {k v} (h : I k v) : I k (v.update ctl 1) := by
    obtain ⟨i,eqn,index,cn,head,rd,counts⟩ := h
    have same (j : ℕ) (ne : j ≠ 256) : (v.update ctl 1) j = v j := by simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
    exact ⟨i,eqn,(same 144 (by decide)).trans index,(same 143 (by decide)).trans cn,
      changeRegs head (fun j hj => same _ (by simp at hj; omega)),
      ⟨fun i => (same _ (by have := (low_row xs a lo i).1; omega)).trans (rd.ids i),
       fun id => (same _ (by have := (low_mask a lo id).1; omega)).trans (rd.masks id)⟩,
      fun k => (same _ (by omega)).trans (counts k)⟩
  have step {k v} (h : I (k+1) v) : ∃ z j, Steps w (.seq (block ops) (.atom (.sub 143 143 Machine.one))) v z j ∧
      j ≤ 12 ∧ SameOutside (writes base C) v z ∧ I k z := by
    obtain ⟨i,total,ptr,cn,header,input,counts⟩ := h
    let ix : Fin xs.length := ⟨i,by omega⟩
    let id := xs[ix.val]
    let c := key id
    have oldBound : rank digits xs c.val i ≤ i :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    change rank (fun id => (key id).val) xs c.val i ≤ i at oldBound
    obtain ⟨run,f,next,counter⟩ := cell a header id c ix.isLt (by omega) lo room ptr
      (input.ids ix) (input.masks id) (counts c)
    let u := evalBlock ops v
    have keep (j : ℕ) (notReg : j ∉ regs) (ne : j ≠ base+c.val) : u j = v j := f _ (by simp [notReg,ne])
    have uc : u 143 = ((k+1 : ℕ) : ℤ) := (keep 143 (by decide) (by omega)).trans cn
    have one := (keep 241 (by decide) (by omega)).trans header.one
    have kw : bits ((k : ℤ)+1) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w (show k+1 ≤ w.hi by omega)
    have ow : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
    let z := u.update 143 k
    have dec : Steps w (.atom (.sub 143 143 Machine.one)) u z 1 := by
      simpa [z,Machine.one,Named.Op.lower,Main.bank,Op.eval,uc,one] using
        Steps.atom (w := w) (m := u) (.sub (143 : Fin 256) 143 Machine.one) (by intro rr hh; cases hh) (by
          simp [safeOp,Machine.one,Named.Op.lower,Main.bank,Op.instruction,memoryAddresses,operands,uc,one,ow,kw]
          omega)
    have unchanged (j : ℕ) (ne : j ≠ 143) : z j = u j := by simp [z,Finsupp.update_apply,ne]
    have inc : insert (base+c.val) regs ⊆ writes base C := Finset.insert_subset
      (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by have := c.isLt; omega⟩))
      ((Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans Finset.subset_union_left))
    have oldCell (j : ℕ) (high : 256 < j) (ne : j ≠ base+c.val) :=
      (unchanged j (by omega)).trans (keep j (by simp [regs]; omega) ne)
    refine ⟨z,12,run.seq dec,le_rfl,(f.mono inc).update (Finset.mem_union_left _ (by simp)) _,
      i+1,by omega,(unchanged _ (by decide)).trans (by simpa [Nat.add_assoc] using next),by simp [z],
      ?_,⟨?_,?_⟩,?_⟩
    · apply changeRegs header
      intro j hj
      have vals : j ≤ 242 ∧ j ≠ 143 ∧ j ∉ regs := by simp [regs] at hj ⊢; omega
      exact (unchanged _ vals.2.1).trans (keep _ vals.2.2 (by omega))
    · exact fun r => (oldCell _ (low_row xs a lo r).1 (by have := (low_row xs a lo r).2; omega)).trans (input.ids r)
    · exact fun r => (oldCell _ (low_mask a lo r).1 (by have := (low_mask a lo r).2; omega)).trans (input.masks r)
    · intro b
      rw [rank_succ _ _ _ _ ix.isLt]
      by_cases eqn : c=b
      · subst b
        simpa only [show (key xs[ix.val]).val=c.val from rfl,ite_true,eq_self] using
          (unchanged _ (by omega)).trans counter
      · have nv : (key xs[i]).val ≠ b.val := fun e => eqn (Fin.ext e)
        have ne : b.val ≠ c.val := Ne.symm nv
        simpa only [ite_eq_right (show (key xs[ix.val]).val ≠ b.val from nv),Nat.add_zero] using (oldCell _ (by omega) (by omega)).trans (counts b)
  obtain ⟨u,k,run,cost,frame,i,total,_,_,_,_,counts⟩ := countDown (counter := (143 : Fin 256))
    I 12 (by (change 256 < _; omega)) ctlIn guard width control step init
  have eqn : i=xs.length := by omega
  exact ⟨u,k,run,cost,frame,fun c => by simpa only [eqn,rank,List.take_length] using counts c⟩

end LinftySVP.Layered.Main.Impl.Terminal.Stable.Histogram
