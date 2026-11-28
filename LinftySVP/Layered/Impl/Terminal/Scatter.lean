import LinftySVP.Layered.Impl.Terminal.ScatterStep

/-! The entire reverse ID-scatter pass. A bucket's live counter equals its
cumulative start plus the number of still unprocessed occurrences of that key. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Stable
open Algorithm Structured Kit ReduceBasis

def scatterWrites {w N C s n} (a : Arena w N C s n) :=
  (insert 143 (insert ctl scatterRegs)) ∪ (Finset.Ico a.offsets (a.offsets+C) ∪ Finset.Ico a.ids (a.ids+n))

structure InputRows {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length) (key : Fin N → Fin C)
    (m : Memory) : Prop where
  ids : ∀ i : Fin xs.length, m (recordCell a i.val) = ((a.leftSize+xs[i.val].val : ℕ) : ℤ)
  masks : ∀ id : Fin N, m (maskCell a id) = (key id).val

private def Inv {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length) (key : Fin N → Fin C)
    (left : ℕ) (m : Memory) : Prop :=
  left ≤ xs.length ∧ m 143 = left ∧ m 144 = ((s+left : ℕ) : ℤ) ∧ Registers a m ∧ InputRows xs a key m ∧
  (∀ c : Fin C, m (a.offsets+c.val) = ((start (fun id => (key id).val) xs c.val +
      rank (fun id => (key id).val) xs c.val left : ℕ) : ℤ)) ∧
  ∀ i : Fin xs.length, left ≤ i.val → m (a.ids+address (fun id => (key id).val) xs i) = (xs[i.val].val : ℤ)

private theorem kept_regs {w N C s n} {a : Arena w N C s n} {m t : Memory} (h : Registers a m)
    (keep : ∀ j ∈ ([146,147,151,155,156,241,242] : List ℕ), t j = m j) : Registers a t :=
  ⟨(keep _ (by decide)).trans h.records,(keep _ (by decide)).trans h.masks,
   (keep _ (by decide)).trans h.offsets,(keep _ (by decide)).trans h.left,
   (keep _ (by decide)).trans h.ids,(keep _ (by decide)).trans h.one,(keep _ (by decide)).trans h.two⟩

private theorem source_before {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length)
    (i : Fin xs.length) : 257 < recordCell a i.val ∧ recordCell a i.val < a.offsets := by
  have hs := a.recordEnd
  have hm := a.maskEnd
  have low := a.recordsHigh
  have ix := i.isLt
  unfold recordCell
  omega

private theorem mask_before {w N C s n} (a : Arena w N C s n) (id : Fin N) :
    257 < maskCell a id ∧ maskCell a id < a.offsets := by
  have hs := a.recordEnd
  have hm := a.maskEnd
  have low := a.recordsHigh
  have ix := id.isLt
  unfold maskCell
  omega

private theorem stable {w N C s} {xs : List (Fin N)} {a : Arena w N C s xs.length} {key k m}
    (h : Inv xs a key k m) : Inv xs a key k (m.update ctl 1) := by
  obtain ⟨bound,lim,pos,regs,rows,ends,done⟩ := h
  have keep (j : ℕ) (ne : j ≠ 256) : (m.update ctl 1) j = m j := by simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
  have low := a.recordsHigh
  have a1 := a.recordEnd
  have a2 := a.maskEnd
  have a3 := a.offsetEnd
  refine ⟨bound,(keep 143 (by decide)).trans lim,(keep 144 (by decide)).trans pos,
    kept_regs regs (fun j hj => keep j (by simp at hj; omega)),⟨?_,?_⟩,?_,?_⟩
  · exact fun i => (keep _ (by have := (source_before xs a i).1; omega)).trans (rows.ids i)
  · exact fun i => (keep _ (by have := (mask_before a i).1; omega)).trans (rows.masks i)
  · exact fun c => (keep _ (by omega)).trans (ends c)
  · exact fun i hi => (keep _ (by omega)).trans (done i hi)


private theorem scatter_body {w N C s} {xs : List (Fin N)} {a : Arena w N C s xs.length} {key k m}
    (h : Inv xs a key (k+1) m) :
    ∃ u j, Steps w (.seq (block scatterOps) (.atom (.sub 143 143 Machine.one))) m u j ∧ j ≤ 15 ∧
      SameOutside (scatterWrites a) m u ∧ Inv xs a key k u := by
  obtain ⟨bound,cnt,pos,regs,rows,ends,done⟩ := h
  let i : Fin xs.length := ⟨k,bound⟩
  let id := xs[i.val]
  let c := key id
  let digits := fun id => (key id).val
  let slot := address digits xs i
  have slotIn : slot < xs.length := (address_lt digits xs i).trans_le (end_le ..)
  have oldEnd : start digits xs c.val + rank digits xs c.val (k+1) = slot+1 := by
    rw [rank_succ _ _ _ _ (show k < xs.length from bound)]
    change start digits xs c.val+(rank digits xs c.val k + (if c.val=c.val then 1 else 0)) = _
    simp [slot,address,c,id,i,digits,Nat.add_assoc]
  have ptr : m 144 = ((s+k+1 : ℕ) : ℤ) := by simpa [Nat.add_assoc] using pos
  obtain ⟨step,frame,next,jp,write⟩ := scatter_cell a regs id c bound slotIn ptr (rows.ids i) (rows.masks id)
    (oldEnd ▸ ends c)
  let v := evalBlock scatterOps m
  have low := a.recordsHigh
  have a1 := a.recordEnd
  have a2 := a.maskEnd
  have a3 := a.offsetEnd
  have cap := a.idsEnd
  have cBound := c.isLt
  have keep (j : ℕ) (nr : j ∉ scatterRegs) (nc : j ≠ a.offsets+c.val) (ni : j ≠ a.ids+slot) : v j = m j :=
    frame j (by simp [nr,nc,ni])
  have br : v 143 = ((k+1 : ℕ) : ℤ) := (keep 143 (by decide) (by omega) (by omega)).trans cnt
  have lit : v 241 = 1 := (keep 241 (by decide) (by omega) (by omega)).trans regs.one
  have kw : bits ((k : ℤ)+1) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w (show k+1 ≤ w.hi by omega)
  have ow : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  let u := v.update 143 k
  have dec : Steps w (.atom (.sub 143 143 Machine.one)) v u 1 := by
    simpa [u,Machine.one,Named.Op.lower,bank,Op.eval,br,lit] using
      Steps.atom (w := w) (m := v) (.sub (143 : Fin 256) 143 Machine.one) (by intro d e; cases e) (by
        simp [safeOp,Machine.one,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,br,lit,ow,kw]
        omega)
  have new (j : ℕ) (ne : j ≠ 143) : u j = v j := by simp [u,Finsupp.update_apply,ne]
  have preserved (j : ℕ) (jh : 256 < j) (nc : j ≠ a.offsets+c.val) (ni : j ≠ a.ids+slot) :
      u j = m j := (new j (by omega)).trans (keep j (by simp [scatterRegs]; omega) nc ni)
  have sub : scatterRegs ∪ {a.offsets+c.val,a.ids+slot} ⊆ scatterWrites a := by
    intro j hj
    rcases Finset.mem_union.mp hj with reg|cells
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem reg))
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert,Finset.mem_singleton] at cells
      simp only [Finset.mem_union,Finset.mem_Ico]; omega
  refine ⟨u,15,step.seq dec,le_rfl,(frame.mono sub).update (Finset.mem_union_left _ (by simp)) _,
    by omega,by simp [u],(new 144 (by decide)).trans next,?_,⟨?_,?_⟩,?_,?_⟩
  · apply kept_regs regs
    intro j hj
    have fact : j ≤ 242 ∧ j ≠ 143 ∧ j ∉ scatterRegs := by
      simp [scatterRegs] at hj ⊢; omega
    exact (new _ fact.2.1).trans (keep j fact.2.2 (by omega) (by omega))
  · intro r
    obtain ⟨lo,hi⟩ := source_before xs a r
    exact (preserved _ (by omega) (by omega) (by omega)).trans (rows.ids r)
  · intro r
    obtain ⟨lo,hi⟩ := mask_before a r
    exact (preserved _ (by omega) (by omega) (by omega)).trans (rows.masks r)
  · intro q
    by_cases same : q=c
    · subst q
      exact (new _ (by omega)).trans jp
    · have nq : q.val ≠ c.val := fun a => same (Fin.ext a)
      have qlt := q.isLt
      have prior := ends q
      have changeRank : rank digits xs q.val (k+1) = rank digits xs q.val k := by
        rw [rank_succ _ _ _ _ bound]
        simp [show digits xs[k] ≠ q.val from Ne.symm nq]
      change m (a.offsets+q.val) = ((start digits xs q.val+rank digits xs q.val (k+1) : ℕ) : ℤ) at prior
      rw [changeRank] at prior
      exact (preserved _ (by omega) (by omega) (by omega)).trans prior
  · intro r hr
    by_cases eqn : r=i
    · subst r; exact (new _ (by omega)).trans write
    · have ne : address digits xs r ≠ slot := fun eq => eqn (address_injective digits xs eq)
      have diff : r.val ≠ k := fun eq => eqn (Fin.ext eq)
      change u (a.ids+address digits xs r) = _
      have loc : a.ids+address digits xs r ≠ a.ids+slot := fun eq => ne (Nat.add_left_cancel eq)
      exact (preserved _ (by omega) (by omega) loc).trans (done r (by omega))

theorem scatter_path {w N C s} (xs : List (Fin N)) (a : Arena w N C s xs.length) (key : Fin N → Fin C)
    {m : Memory} (regs : Registers a m) (rows : InputRows xs a key m) (counter : m 143 = xs.length)
    (pos : m 144 = ((s+xs.length : ℕ) : ℤ))
    (ends : ∀ c : Fin C, m (a.offsets+c.val) = ((start (fun id => (key id).val) xs c.val +
      (bucket (fun id => (key id).val) xs c.val).length : ℕ) : ℤ)) :
    ∃ u k, Steps w (Machine.counted 143 (block scatterOps)) m u k ∧ k ≤ 18*xs.length+3 ∧
      SameOutside (scatterWrites a) m u ∧ ∀ c : Fin C, let keyNat := fun id => (key id).val
        let b := bucket keyNat xs c.val
        u (a.offsets+c.val) = (start keyNat xs c.val : ℤ) ∧
        ∀ j : Fin b.length, u (a.ids+(start keyNat xs c.val+j.val)) = (b[j.val].val : ℤ) := by
  have low := a.recordsHigh
  have r1 := a.recordEnd
  have r2 := a.maskEnd
  have r3 := a.offsetEnd
  have room := a.idsEnd
  have reg : ctl < w.hi := by change 256 < _; omega
  have ctlIn : ctl ∈ scatterWrites a := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have init : Inv xs a key xs.length m := ⟨le_rfl,counter,pos,regs,rows,
    fun c => by simpa only [rank,List.take_length] using ends c,fun i hi => by have := i.isLt; omega⟩
  have guard {k t} (h : Inv xs a key k t) : t 143 = (k : ℤ) := h.2.1
  have width {k t} (h : Inv xs a key k t) : bits (t 143) ≤ (w.env 0).width :=
    guard h ▸ Merge.Rank.address_word w (h.1.trans (by omega))
  obtain ⟨u,k,run,cost,same,_,_,_,_,_,starts,data⟩ := countDown (counter := (143 : Fin 256)) (Inv xs a key)
    15 reg ctlIn guard width (fun h => stable h) (fun h => scatter_body h) init
  refine ⟨u,k,run,cost,same,fun c => ⟨by simpa [rank,bucket] using starts c,?_⟩⟩
  intro j
  obtain ⟨i,eq,ir,load⟩ := rank_of_entry (fun id => (key id).val) xs c.val j
  have written := data i (Nat.zero_le _)
  change u (a.ids+(start _ xs _ + rank _ xs _ _)) = (xs[i.val].val : ℤ) at written
  dsimp only at written eq ir
  rw [eq,ir,load] at written
  exact written

end LinftySVP.Layered.Main.Impl.Terminal.Stable
