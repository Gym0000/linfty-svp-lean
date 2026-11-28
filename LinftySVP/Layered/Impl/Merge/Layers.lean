import LinftySVP.Layered.Impl.Merge.Lookup
import LinftySVP.Search.PrefixRuntimeMath

/-! Row-major suffix sums. The frozen packed tree can be recovered from these
scalar rows and the contiguous occurrence buckets. The runtime cell recurrence
adds the preceding cell at the current stride only at positive ternary digits. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Layers
open Algorithm Structured Search PrefixRuntimeScheduler Kit

private def counts {ι : Type} {n} (t : FiniteTable 3 (List ι) n) := FiniteTable.map List.length t

def Rows (a : Lookup.Arena) (m : Memory) {n} (t : FiniteTable 3 (List (Fin a.nRight)) n)
    (base offset : ℕ) : Prop :=
  ∀ k ≤ n, ∀ i < 3^n, let v := layerValues 3 (tableValues (counts t)) k i
    m (base+(n-k)*a.pitch+offset+i) = (v : ℤ) ∧ v ≤ a.nRight

def Buckets (a : Lookup.Arena) (m : Memory) {n} (t : FiniteTable 3 (List (Fin a.nRight)) n)
    (offset : ℕ) : Prop :=
  ∀ b : ClassVector 3 n, let bucket := FiniteTable.lookup t b
    ∃ start : ℕ, m (a.offsets+(offset+b.code.val)) = start ∧ start+bucket.length ≤ a.nRight ∧
      ∀ i : Fin bucket.length, m (a.ids+(start+i.val)) = (bucket[i.val].val : ℕ)

/-- Sufficient invariants for the builder. Each word has an explicit
row-major address, including the occurrence IDs read at the leaves. -/
theorem stored_of_rows {a m n} (t : FiniteTable 3 (List (Fin a.nRight)) n) (base offset : ℕ)
    (rows : Rows a m t base offset) (buckets : Buckets a m t offset) :
    Lookup.Stored a m (buildPackedQueryTree t) base offset := by
  induction n generalizing base offset with
  | zero =>
    have read : tableValues (counts t) 0 = t.length := tableValues_code (counts t) .nil
    refine ⟨by simpa [layerValues,read,buildPackedQueryTree] using rows 0 le_rfl 0 (by decide),?_⟩
    simpa [ClassVector.code,FiniteTable.lookup,buildPackedQueryTree] using buckets .nil
  | succ n ih =>
    constructor
    · intro u
      have row := rows (n+1) le_rfl u.code.val u.code.isLt
      rw [full_layers_lookup (by decide : 0 < 3)] at row
      simpa [FiniteTable.getElem_flatten,counts] using row
    · intro i
      rw [Vector.getElem_map]
      apply ih t[i.val] (base+a.pitch) (offset+i.val*3^n)
      · intro k hk j hj
        have room := Nat.mul_le_mul_right (3^n) i.isLt
        rw [Nat.succ_mul] at room
        have index : i.val*3^n+j < 3^(n+1) := by rw [pow_succ]; omega
        have row := rows k (by omega) _ index
        dsimp only at row ⊢
        rw [layers_shift 3 n i.val _ (by decide) k hk j hj] at row
        have sub (x : ℕ) (hx : x ≤ j) :
            tableValues (counts t) (i.val*3^n+x) = tableValues (counts t[i.val]) x := by
          simpa [counts,FiniteTable.map] using tableValues_row (counts t) i x (by omega)
        rw [layers_congr 3 k _ _ (by decide) j sub] at row
        have diff : n+1-k = n-k+1 := by omega
        simpa [diff,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using row
      · intro b
        obtain ⟨start,head,fit,ids⟩ := buckets (.cons i b)
        refine ⟨start,by simpa [ClassVector.code,Nat.add_assoc] using head,fit,?_⟩
        intro ix
        exact ids ix

def Reads (m : Memory) (p C : ℕ) (f : ℕ → ℕ) := ∀ i < C, m (p+i) = (f i : ℤ)
private def regs : Finset ℕ := {114,116,117,118,119,ctl}
private def cellWrites (p : ℕ) := insert p regs

private theorem word {w : Window} {x : ℕ} (le : x ≤ w.hi) : bits (x : ℤ) ≤ (w.env 0).width :=
  Rank.address_word w le

local macro "layer_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,
    regs,cellWrites,show ctl = 256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | omega | rfl | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

private def readTrace (src dst stride i x : ℕ) : List Words.Instruction :=
  [.add 116 110 114 src i,.load 117 116 (src+i) x,.add 116 113 114 dst i,
   .div 118 114 111 i stride,.mod 118 118 15 (i/stride) 3]

private theorem read_cell {w : Window} {m : Memory} {src dst stride i x : ℕ}
    (s : m 110 = src) (d : m 113 = dst) (str : m 111 = stride) (idx : m 114 = i) (three : m 15 = 3)
    (read : m (src+i) = x) (high : 256 < dst) (source : dst ≤ src) (room : src+i < w.hi)
    (hs : stride ≤ w.hi) (bound : x ≤ w.hi) :
    let v := evalBlock Machine.layerRead m
    Steps w (block Machine.layerRead) m v 5 ∧ SameOutside regs m v ∧
      v 116 = (dst+i : ℕ) ∧ v 117 = x ∧ v 118 = (i/stride%3 : ℕ) := by
  have div := Nat.div_le_self i stride
  have ok : Words.valid w regs (readTrace src dst stride i x) m := by unfold readTrace; layer_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.layerRead m at safe
  change writesIn regs Machine.layerRead m at writes
  change evalBlock Machine.layerRead m = Words.replay (readTrace src dst stride i x) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_,?_⟩
  all_goals rw [state]; unfold readTrace; layer_words

private def addTrace (dst stride i x prev : ℕ) : List Words.Instruction :=
  [.sub 119 116 111 (dst+i) stride,.load 119 119 (dst+(i-stride)) prev,.add 117 117 119 x prev]

private theorem add_cell {w : Window} {m : Memory} {dst stride i x prev : ℕ}
    (d : m 116 = (dst+i : ℕ)) (str : m 111 = stride) (old : m 117 = x)
    (read : m (dst+(i-stride)) = prev) (high : 256 < dst) (room : dst+i < w.hi)
    (le : stride ≤ i) (bx : x ≤ w.hi) (bp : prev ≤ w.hi) :
    let v := evalBlock Machine.layerAdd m
    Steps w (block Machine.layerAdd) m v 3 ∧ SameOutside regs m v ∧ v 116 = (dst+i : ℕ) ∧ v 117 = (x+prev : ℕ) := by
  have ok : Words.valid w regs (addTrace dst stride i x prev) m := by
    unfold addTrace; layer_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.layerAdd m at safe
  change writesIn regs Machine.layerAdd m at writes
  change evalBlock Machine.layerAdd m = Words.replay (addTrace dst stride i x prev) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_⟩
  all_goals rw [state]; unfold addTrace; layer_words

private def writeTrace (dst i x : ℕ) : List Words.Instruction :=
  [.store 116 117 (dst+i) x,.add 114 114 13 i 1]

private theorem write_cell {w : Window} {m : Memory} {dst i x : ℕ}
    (d : m 116 = (dst+i : ℕ)) (old : m 117 = x) (idx : m 114 = i) (one : m 13 = 1)
    (high : 256 < dst) (room : dst+i < w.hi) (bound : x ≤ w.hi) :
    let v := evalBlock Machine.layerWrite m
    Steps w (block Machine.layerWrite) m v 2 ∧ SameOutside (cellWrites (dst+i)) m v ∧
      v 114 = (i+1 : ℕ) ∧ v (dst+i) = x := by
  have ok : Words.valid w (cellWrites (dst+i)) (writeTrace dst i x) m := by unfold writeTrace; layer_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.layerWrite m at safe
  change writesIn (cellWrites (dst+i)) Machine.layerWrite m at writes
  change evalBlock Machine.layerWrite m = Words.replay (writeTrace dst i x) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_⟩
  all_goals rw [state]; unfold writeTrace; layer_words

/-- A cell of the actual count-layer pass, including its source lookup,
conditional lookup in the partially written destination, and final store. -/
theorem cell_steps {w : Window} {m : Memory} {src dst stride i : ℕ} (f : ℕ → ℕ)
    (s : m 110 = src) (d : m 113 = dst) (str : m 111 = stride) (idx : m 114 = i)
    (one : m 13 = 1) (three : m 15 = 3) (raw : m (src+i) = f i)
    (high : 256 < dst) (source : dst ≤ src) (room : src+i < w.hi)
    (pos : 0 < stride) (hs : stride ≤ w.hi) (bound : f i ≤ w.hi)
    (prefixRows : ∀ j < i, m (dst+j) = (RuntimePrefix.coordinateValue 3 stride f j : ℕ))
    (valueBound : RuntimePrefix.coordinateValue 3 stride f i ≤ w.hi) :
    ∃ z k, Steps w Machine.layerCell m z k ∧ k ≤ 11 ∧ SameOutside (cellWrites (dst+i)) m z ∧
      z 114 = (i+1 : ℕ) ∧ z (dst+i) = (RuntimePrefix.coordinateValue 3 stride f i : ℕ) := by
  let v := evalBlock Machine.layerRead m
  obtain ⟨head,frame,addr,val,digit⟩ := read_cell s d str idx three raw high source room hs bound
  change v 116 = (dst+i : ℕ) at addr
  change v 117 = (f i : ℕ) at val
  change v 118 = (i/stride%3 : ℕ) at digit
  have reg : ctl < w.hi := by change 256 < _; omega
  have dw : bits (v 118) ≤ (w.env 0).width := by
    rw [digit]; exact word ((Nat.mod_lt _ (by decide : 0 < 3)).le.trans (by omega))
  have mid : ∃ u k, Steps w (.ifPos 118 (block Machine.layerAdd) .skip) v u k ∧ k ≤ 4 ∧
      SameOutside regs v u ∧ u 116 = (dst+i : ℕ) ∧
      u 117 = (RuntimePrefix.coordinateValue 3 stride f i : ℕ) ∧ u 114 = i := by
    have vi : v 114 = i := by simpa [v,Machine.layerRead,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using idx
    by_cases yes : 0 < i/stride%3
    · have le := RuntimePrefix.stride_le_index 3 stride i yes
      have prev := (prefixRows (i-stride) (by omega))
      have pre : v (dst+(i-stride)) = (RuntimePrefix.coordinateValue 3 stride f (i-stride) : ℕ) :=
        (frame _ (by simp [regs,show ctl = 256 by rfl]; omega)).trans prev
      have st := (frame 111 (by decide)).trans str
      have recurrence := RuntimePrefix.coordinateValue_positive 3 stride f i pos yes
      have b := valueBound; rw [recurrence] at b
      obtain ⟨g,gf,goal,value⟩ := add_cell addr st val pre high (by omega) le bound (by omega)
      have ireg : (evalBlock Machine.layerAdd v) 114 = i := by
        simpa [Machine.layerAdd,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using vi
      exact ⟨_,_,Steps.ifTrue (r := (118 : Fin 256)) (by change 0 < v 118; rw [digit]; exact_mod_cast yes) reg dw g,
        by decide,gf,goal,recurrence ▸ value,ireg⟩
    · have zero : i/stride%3 = 0 := by omega
      have recurrence := RuntimePrefix.coordinateValue_zero 3 stride f i zero
      have same : SameOutside regs v (v.update ctl 1) := by
        intro j hj
        have ne : j ≠ ctl := by intro eq; subst j; simp [regs] at hj
        simp [Finsupp.update_apply,ne]
      refine ⟨_,_,Steps.ifFalse (r := (118 : Fin 256)) (by change ¬0 < v 118; rw [digit,zero]; decide) reg dw
        (Steps.skip w v),by decide,same,?_,?_,?_⟩ <;>
        simp [Finsupp.update_apply,show ctl = 256 by rfl,addr,val,recurrence,vi]
  obtain ⟨u,k,branch,boundK,keep,ua,uv,ui⟩ := mid
  have before := frame.trans keep
  obtain ⟨tail,tf,zi,zv⟩ := write_cell ua uv ui ((before 13 (by decide)).trans one) high (by omega) valueBound
  exact ⟨_,_,head.seq (branch.seq (tail.seq (Steps.skip w _))),by omega,
    (before.mono (Finset.subset_insert _ _)).trans tf,zi,zv⟩

def passWrites (dst C : ℕ) := insert 115 regs ∪ cellRange dst C

private theorem pass_loop (f : ℕ → ℕ) {w : Window} {src dst stride C : ℕ} (left i : ℕ)
    (sum : i+left = C) (m : Memory) (s : m 110 = src) (d : m 113 = dst) (str : m 111 = stride)
    (idx : m 114 = i) (remaining : m 115 = left) (one : m 13 = 1) (three : m 15 = 3)
    (raw : Reads m src C f) (written : Reads m dst i (RuntimePrefix.coordinateValue 3 stride f))
    (high : 256 < dst) (apart : dst+C ≤ src) (room : src+C ≤ w.hi)
    (pos : 0 < stride) (hs : stride ≤ w.hi) (bound : ∀ j < C, f j ≤ w.hi)
    (values : ∀ j < C, RuntimePrefix.coordinateValue 3 stride f j ≤ w.hi) :
    ∃ z k, Steps w (Machine.countdown 115 Machine.layerCell) m z k ∧ k ≤ 15*left+3 ∧
      SameOutside (passWrites dst C) m z ∧ Reads z dst C (RuntimePrefix.coordinateValue 3 stride f) := by
  have reg : ctl < w.hi := by change 256 < _; omega
  induction left generalizing i m with
  | zero =>
    have off : ¬0 < m 115 := by rw [remaining]; decide
    have stop := Steps.whileDone (r := (115 : Fin 256)) (body := .seq Machine.layerCell (.atom (.sub 115 115 13)))
      off reg (by change bits (m 115) ≤ _; rw [remaining]; exact Nat.zero_le _)
    have same : SameOutside (passWrites dst C) m (m.update ctl 1) := by
      intro j hj
      have ne : j ≠ ctl := by intro eq; subst j; simp [passWrites,regs] at hj
      simp [Finsupp.update_apply,ne]
    refine ⟨_,_,stop,by decide,same,?_⟩
    intro j hj
    simpa only [Finsupp.update_apply,show dst+j ≠ ctl by change _ ≠ 256; omega,ite_false]
      using written j (by omega)
  | succ left ih =>
    have lt : i < C := by omega
    obtain ⟨u,j,cell,paid,keep,idx',stored⟩ := cell_steps f s d str idx one three (raw i lt)
      high (by omega) (by omega) pos hs (bound _ lt) written (values _ lt)
    have rest : u 115 = (left+1 : ℕ) :=
      (keep 115 (by simp [cellWrites,regs,show ctl = 256 by rfl]; omega)).trans remaining
    have unit := (keep 13 (by simp [cellWrites,regs,show ctl = 256 by rfl]; omega)).trans one
    have dec := Lookup.dec_steps rest unit reg (by omega)
    let v := (u.update 115 left).update ctl 1
    let changed := insert 115 (cellWrites (dst+i))
    have stepFrame : SameOutside changed m v := by
      intro a ha
      have fresh : a ≠ 115 ∧ a ∉ cellWrites (dst+i) := by simpa only [changed,Finset.mem_insert,not_or] using ha
      have ne : a ≠ ctl := by intro e; subst a; simp [cellWrites,regs] at fresh
      simp only [v,Finsupp.update_apply,ite_eq_right ne,ite_eq_right fresh.1,keep a fresh.2]
    have ireg : v 114 = (i+1 : ℕ) := by simpa [v,Finsupp.update_apply,show ctl = 256 by rfl] using idx'
    have rreg : v 115 = left := by simp [v,Finsupp.update_apply,show ctl = 256 by rfl]
    have row : Reads v src C f := by
      intro a ha
      exact (stepFrame _ (by simp [changed,cellWrites,regs,show ctl = 256 by rfl]; omega)).trans (raw _ ha)
    have done : Reads v dst (i+1) (RuntimePrefix.coordinateValue 3 stride f) := by
      intro a ha
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt | eq
      · exact (stepFrame _ (by simp [changed,cellWrites,regs,show ctl = 256 by rfl]; omega)).trans (written _ lt)
      · subst a
        simpa [v,Finsupp.update_apply,show ctl = 256 by rfl,show dst+i ≠ 256 by omega,
          show dst+i ≠ 115 by omega] using stored
    have fixed (a : ℕ) (ha : a < 114) : v a = m a := stepFrame a (by
      simp [changed,cellWrites,regs,show ctl = 256 by rfl]; omega)
    obtain ⟨z,k,more,bnd,frame,out⟩ := ih (i+1) (by omega) v ((fixed 110 (by decide)).trans s)
      ((fixed 113 (by decide)).trans d) ((fixed 111 (by decide)).trans str) ireg rreg
      ((fixed 13 (by decide)).trans one) ((fixed 15 (by decide)).trans three) row done
    have placed := Steps.whileMore (r := (115 : Fin 256))
      (by change 0 < m 115; rw [remaining]; positivity) reg
      (by change bits (m 115) ≤ _; rw [remaining]; exact word (by omega)) (cell.seq dec) more
    have sub : changed ⊆ passWrites dst C := by
      intro a ha
      simp only [changed,cellWrites,Finset.mem_insert] at ha
      rcases ha with rfl | rfl | ha
      · exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
      · exact Finset.mem_union_right _ (by simp [cellRange,lt])
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ha)
    exact ⟨_,_,placed,by omega,(stepFrame.mono sub).trans frame,out⟩

/-- One complete physical pass. All previous layers and every caller word
outside the destination and the loop registers survive all C iterations. -/
theorem pass_steps (f : ℕ → ℕ) {w : Window} {m : Memory} {src dst stride C : ℕ}
    (s : m 110 = src) (d : m 113 = dst) (str : m 111 = stride) (idx : m 114 = 0)
    (remaining : m 115 = C) (one : m 13 = 1) (three : m 15 = 3)
    (raw : Reads m src C f) (high : 256 < dst) (apart : dst+C ≤ src) (room : src+C ≤ w.hi)
    (pos : 0 < stride) (hs : stride ≤ w.hi) (bound : ∀ j < C, f j ≤ w.hi)
    (values : ∀ j < C, RuntimePrefix.coordinateValue 3 stride f j ≤ w.hi) :
    ∃ z k, Steps w (Machine.countdown 115 Machine.layerCell) m z k ∧ k ≤ 15*C+3 ∧
      SameOutside (passWrites dst C) m z ∧ Reads z dst C (RuntimePrefix.coordinateValue 3 stride f) :=
  pass_loop f C 0 (Nat.zero_add _) m s d str idx remaining one three raw (by intro j hj; omega)
    high apart room pos hs bound values

private def bankCells : Finset ℕ := Finset.Ico 110 120 ∪ {ctl}
private def prepareTrace (dst C : ℕ) : List Words.Instruction :=
  [.sub 113 110 42 (dst+C) C,.lit 114 0,.add 115 42 12 C 0]
private def nextTrace (dst stride : ℕ) : List Words.Instruction :=
  [.add 110 113 12 dst 0,.mul 111 111 15 stride 3]

private theorem begin_steps {w : Window} {m : Memory} {dst C : ℕ} (base : m 110 = (dst+C : ℕ))
    (pitch : m 42 = C) (zero : m 12 = 0) (high : 256 < dst) (room : dst+C ≤ w.hi) :
    let z := evalBlock Machine.layerBegin m
    Steps w (block Machine.layerBegin) m z 3 ∧ SameOutside bankCells m z ∧
      z 113 = dst ∧ z 114 = 0 ∧ z 115 = C := by
  have ok : Words.valid w bankCells (prepareTrace dst C) m := by unfold prepareTrace bankCells; layer_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.layerBegin m at safe
  change writesIn bankCells Machine.layerBegin m at writes
  change evalBlock Machine.layerBegin m = Words.replay (prepareTrace dst C) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_,?_⟩
  all_goals rw [state]; unfold prepareTrace; layer_words

private theorem next_steps {w : Window} {m : Memory} {dst stride : ℕ} (base : m 113 = dst)
    (str : m 111 = stride) (zero : m 12 = 0) (three : m 15 = 3)
    (high : 256 < dst) (room : dst ≤ w.hi) (hs : stride ≤ w.hi) :
    let z := evalBlock Machine.layerNext m
    Steps w (block Machine.layerNext) m z 2 ∧ SameOutside bankCells m z ∧
      z 110 = dst ∧ z 111 = (stride*3 : ℕ) := by
  have ok : Words.valid w bankCells (nextTrace dst stride) m := by unfold nextTrace bankCells; layer_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w Machine.layerNext m at safe
  change writesIn bankCells Machine.layerNext m at writes
  change evalBlock Machine.layerNext m = Words.replay (nextTrace dst stride) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_⟩
  all_goals rw [state]; unfold nextTrace; layer_words

private def rowWrites (dst C : ℕ) := bankCells ∪ cellRange dst C

private theorem whole_pass {w : Window} {m : Memory} {dst C stride left : ℕ} (f : ℕ → ℕ)
    (base : m 110 = (dst+C : ℕ)) (pitch : m 42 = C) (counter : m 112 = left) (str : m 111 = stride)
    (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3) (high : 256 < dst)
    (room : dst+C+C ≤ w.hi) (pos : 0 < stride) (hs : stride ≤ w.hi) (raw : Reads m (dst+C) C f)
    (bound : ∀ j < C, f j ≤ w.hi) (values : ∀ j < C, RuntimePrefix.coordinateValue 3 stride f j ≤ w.hi) :
    ∃ z k, Steps w Machine.layerPass m z k ∧ k ≤ 15*C+8 ∧ SameOutside (rowWrites dst C) m z ∧
      z 110 = dst ∧ z 111 = (stride*3 : ℕ) ∧ z 112 = left ∧ Reads z dst C (RuntimePrefix.coordinateValue 3 stride f) := by
  let v := evalBlock Machine.layerBegin m
  obtain ⟨head,frame,d,idx,count⟩ := begin_steps (w := w) base pitch zero high (by omega)
  have hold (i : ℕ) (hi : i ∉ ({113,114,115} : Finset ℕ)) : v i = m i := by
    simp [v,Machine.layerBegin,Machine.mov,Machine.Reg.zero,Machine.Reg.capacity,evalBlock,
      Named.Op.lower,bank,Op.eval,Finsupp.update_apply]; simp at hi; (repeat' split) <;> omega
  have src : Reads v (dst+C) C f := fun i hi =>
    (frame _ (by simp [bankCells,show ctl = 256 by rfl]; omega)).trans (raw _ hi)
  obtain ⟨u,j,inner,jb,inside,out⟩ := pass_steps f ((hold 110 (by decide)).trans base) d
    ((hold 111 (by decide)).trans str) idx count ((hold 13 (by decide)).trans one)
    ((hold 15 (by decide)).trans three) src high le_rfl room pos hs bound values
  have rest (i : ℕ) (lo : i < 114) : u i = v i := inside i (by
    simp [passWrites,regs,cellRange,show ctl = 256 by rfl]; omega)
  have locked (i : ℕ) (lo : i < 113) : u i = m i := (rest i (by omega)).trans
    (hold i (by simp; omega))
  obtain ⟨tail,changed,goal,suc⟩ := next_steps (w := w) ((rest 113 (by decide)).trans d) ((locked 111 (by decide)).trans str)
    ((locked 12 (by decide)).trans zero) ((locked 15 (by decide)).trans three) high (by omega) hs
  have part : passWrites dst C ⊆ rowWrites dst C := by
    exact Finset.union_subset_union (by decide : insert 115 regs ⊆ bankCells) (fun _ h => h)
  have old : (evalBlock Machine.layerNext u) 112 = u 112 := by
    simp [Machine.layerNext,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  refine ⟨_,_,head.seq (inner.seq (tail.seq (Steps.skip w _))),by omega,
    (frame.mono Finset.subset_union_left).trans ((inside.mono part).trans (changed.mono Finset.subset_union_left)),
    goal,suc,old.trans ((locked 112 (by decide)).trans counter),?_⟩
  intro i hi
  exact (changed _ (by simp [bankCells,show ctl = 256 by rfl]; omega)).trans (out _ hi)

def tableWrites (base n C : ℕ) := bankCells ∪ cellRange base (n*C)

private theorem build_loop {w : Window} {base n C : ℕ} (f : ℕ → ℕ) (rem done : ℕ) (dim : done+rem = n)
    (m : Memory) (cur : m 110 = (base+rem*C : ℕ)) (str : m 111 = (3^done : ℕ))
    (counter : m 112 = rem) (pitch : m 42 = C) (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3)
    (high : 256 < base) (room : base+(n+1)*C ≤ w.hi) (capacity : C = 3^n)
    (old : ∀ j ≤ done, Reads m (base+(n-j)*C) C (layerValues 3 f j))
    (bounded : ∀ j ≤ n, ∀ i < C, layerValues 3 f j i ≤ w.hi) :
    ∃ z k, Steps w (Machine.countdown 112 Machine.layerPass) m z k ∧ k ≤ rem*(15*C+12)+3 ∧
      SameOutside (tableWrites base n C) m z ∧ ∀ j ≤ n, Reads z (base+(n-j)*C) C (layerValues 3 f j) := by
  have reg : ctl < w.hi := by change 256 < _; omega
  induction rem generalizing done m with
  | zero =>
    have off : ¬0 < m 112 := by rw [counter]; decide
    have stop := Steps.whileDone (r := (112 : Fin 256)) (body := .seq Machine.layerPass (.atom (.sub 112 112 13)))
      off reg (by change bits (m 112) ≤ _; rw [counter]; exact Nat.zero_le _)
    have same : SameOutside (tableWrites base n C) m (m.update ctl 1) := by
      intro i hi
      have ne : i ≠ ctl := by intro eq; subst i; simp [tableWrites,bankCells] at hi
      simp [Finsupp.update_apply,ne]
    refine ⟨_,_,stop,by simp,same,?_⟩
    intro j hj i hi
    simpa only [Finsupp.update_apply,ite_eq_right (show base+(n-j)*C+i ≠ ctl by change _ ≠ 256; omega)]
      using old j (by omega) i hi
  | succ rem ih =>
    let dest := base+rem*C
    have srcEq : base+(rem+1)*C = dest+C := by simp [dest,Nat.add_mul,Nat.add_assoc]
    have rowRoom : dest+C+C ≤ w.hi := by
      have mul := Nat.mul_le_mul_right C (show rem+2 ≤ n+1 by omega)
      simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at mul
      have r := room
      rw [Nat.add_mul,Nat.one_mul] at r
      dsimp [dest]; omega
    have strOK := Nat.pow_le_pow_right (n := 3) (by decide) (show done ≤ n by omega)
    have capLe := Nat.le_mul_of_pos_left C (Nat.succ_pos n)
    change C ≤ (n+1)*C at capLe
    have dx : n-done = rem+1 := by omega
    have src := old done le_rfl
    rw [dx,srcEq] at src
    have vals := bounded (done+1) (by omega)
    obtain ⟨u,j,row,jb,changed,ptr,pow,ct,got⟩ := whole_pass (layerValues 3 f done) (cur.trans (congrArg Nat.cast srcEq))
      pitch counter str zero one three (show 256 < dest by dsimp [dest]; omega)
      rowRoom (by positivity) (by omega) src (bounded done (by omega)) vals
    have fixed (i : ℕ) (lt : i < 110) : u i = m i := changed i (by
      simp [rowWrites,bankCells,cellRange,dest,show ctl = 256 by rfl]; omega)
    have one' := (fixed 13 (by decide)).trans one
    have remB : rem+1 ≤ w.hi := by
      have small := Nat.lt_two_pow_self (n := n)
      have up := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
      omega
    have dec : Steps w (.atom (.sub 112 112 13)) u (u.update 112 rem) 1 := by
      have safe : safeOp w u ((Named.Op.sub (112 : Fin 256) 112 13).lower bank 0) := by
        change (∀ i ∈ [112,112,13], i < _) ∧ ∀ x ∈ [u 112,u 13], bits x ≤ _
        simpa [ct,one',show 112 < w.hi by omega,show 13 < w.hi by omega] using
          And.intro (word remB) (word (w := w) (x := 1) (by omega))
      simpa [Named.Op.lower,bank,Op.eval,ct,one'] using
        Steps.atom (.sub (112 : Fin 256) 112 13) (by intro r e; cases e) safe
    let v := (u.update 112 rem).update ctl 1
    have after (i : ℕ) (h₁ : i ≠ 112) (h₂ : i ≠ 256) : v i = u i := by simp [v,Finsupp.update_apply,h₁,h₂,show ctl = 256 by rfl]
    have quiet (i : ℕ) (lt : i < 110) : v i = m i := (after i (by omega) (by omega)).trans (fixed i lt)
    have result : ∀ j ≤ done+1, Reads v (base+(n-j)*C) C (layerValues 3 f j) := by
      intro j le i iC
      rw [after (base+(n-j)*C+i) (by omega) (by omega)]
      rcases Nat.lt_or_eq_of_le le with hj | rfl
      · have addr : dest+C ≤ base+(n-j)*C := by
          have bound := Nat.mul_le_mul_right C (show rem+1 ≤ n-j by omega)
          rw [Nat.add_mul,Nat.one_mul] at bound
          dsimp [dest]; omega
        exact (changed _ (by simp [rowWrites,bankCells,cellRange,show ctl = 256 by rfl]; omega)).trans
          (old j (by omega) i iC)
      · have sub : n-(done+1) = rem := by omega
        simpa only [sub,layerValues] using got i iC
    obtain ⟨z,k,rest,bnd,frame,out⟩ := ih (done+1) (by omega) v ((after 110 (by decide) (by decide)).trans ptr)
      (by simpa only [after 111 (by decide) (by decide),pow_succ] using pow)
      (by simp [v,Finsupp.update_apply,show ctl = 256 by rfl]) ((quiet 42 (by decide)).trans pitch)
      ((quiet 12 (by decide)).trans zero) ((quiet 13 (by decide)).trans one) ((quiet 15 (by decide)).trans three) result
    have lift : SameOutside (tableWrites base n C) m v := by
      intro i hi
      have upper := Nat.mul_le_mul_right C (show rem+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at upper
      simp only [tableWrites,Finset.mem_union,not_or] at hi
      have ne : i ≠ 112 ∧ i ≠ 256 := by simp [bankCells,show ctl = 256 by rfl] at hi; omega
      exact (after i ne.1 ne.2).trans (changed _ (by
        simp only [rowWrites,Finset.mem_union,not_or]; refine ⟨hi.1,?_⟩
        simp [cellRange,dest] at hi ⊢; omega))
    have path := Steps.whileMore (r := (112 : Fin 256)) (by change 0 < m 112; rw [counter]; positivity) reg
      (by change bits (m 112) ≤ _; rw [counter]; exact word remB) (row.seq dec) rest
    exact ⟨_,_,path,by rw [Nat.succ_mul]; omega,lift.trans frame,out⟩

private def initTrace (base n C : ℕ) : List Words.Instruction :=
  [.sub 110 60 42 (base+(n+1)*C) C,.lit 111 1,.add 112 40 12 n 0]

/-- Build every count layer from the supplied histogram, on the exact
RAM used by mergeTest. The window below the first layer and the histogram
itself are preserved. -/
theorem build_steps (f : ℕ → ℕ) {w : Window} {m : Memory} {base n C : ℕ}
    (start : m 60 = (base+(n+1)*C : ℕ)) (pitch : m 42 = C) (dim : m 40 = n)
    (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3) (high : 256 < base)
    (room : base+(n+1)*C ≤ w.hi) (capacity : C = 3^n) (raw : Reads m (base+n*C) C f)
    (bounded : ∀ j ≤ n, ∀ i < C, layerValues 3 f j i ≤ w.hi) :
    ∃ z k, Steps w Machine.buildLayers m z k ∧ k ≤ n*(15*C+12)+6 ∧
      SameOutside (tableWrites base n C) m z ∧ ∀ j ≤ n, Reads z (base+(n-j)*C) C (layerValues 3 f j) := by
  let init : Ops := [.sub 110 60 42,.const 111 1,Machine.mov 112 40]
  let v := evalBlock init m
  have plus : (n+1)*C = n*C+C := Nat.succ_mul _ _
  have small := Nat.lt_two_pow_self (n := n)
  have up := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
  have nb : n ≤ w.hi := by omega
  have check : Words.valid w bankCells (initTrace base n C) m := by
    clear capacity; unfold initTrace bankCells; layer_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) check
  change safeBlock w init m at safe
  change writesIn bankCells init m at writes
  change v = Words.replay (initTrace base n C) m at state
  have fixed (i : ℕ) (lt : i < 110) : v i = m i := evalBlock_frame writes i (by simp [bankCells,show ctl = 256 by rfl]; omega)
  have before : ∀ j ≤ 0, Reads v (base+(n-j)*C) C (layerValues 3 f j) := by
    intro j hj i hi; obtain rfl : j = 0 := by omega
    exact (evalBlock_frame writes _ (by simp [bankCells,show ctl = 256 by rfl]; omega)).trans (raw i hi)
  have p : v 110 = (base+n*C : ℕ) := by
    clear capacity; rw [state]; unfold initTrace; layer_words
  have h : v 111 = (3^0 : ℕ) := by rw [state]; unfold initTrace; layer_words
  have count : v 112 = n := by rw [state]; unfold initTrace; layer_words
  obtain ⟨z,k,loop,bnd,frame,out⟩ := build_loop f n 0 (by omega) v p h count ((fixed 42 (by decide)).trans pitch)
    ((fixed 12 (by decide)).trans zero) ((fixed 13 (by decide)).trans one) ((fixed 15 (by decide)).trans three)
    high room capacity before bounded
  exact ⟨_,_,(Steps.block _ safe).seq loop,by change 3+k ≤ _; omega,
    ((evalBlock_frame writes).mono Finset.subset_union_left).trans frame,out⟩

private theorem prefix_le_report {n} (t : FiniteTable 3 ℕ n) (k : ℕ) (u : ClassVector 3 n) :
    FiniteTable.prefixCount k t u ≤ FiniteTable.dominanceSum t u := by
  induction u generalizing k with
  | nil => cases k <;> exact le_rfl
  | @cons n a u ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      apply (ih t[a.val] k).trans
      change FiniteTable.dominanceSum t[a.val] u ≤ ((t.toList.take (a.val+1)).map _).sum
      apply List.le_sum_of_mem
      apply List.mem_map.mpr
      refine ⟨t[a.val],?_,rfl⟩
      have i : a.val < (t.toList.take (a.val+1)).length := by simp [a.isLt]
      simpa only [List.getElem_take,Vector.getElem_toList] using List.getElem_mem i

private theorem occurrence_bound {α : Type} {n} (Y : Moments.OccurrenceList α)
    (category : α → Fin n → Fin 3) (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < 3^n) :
    let t := histogram (InternalWork.occurrenceRecords Y category)
    layerValues 3 (tableValues (counts t)) k i ≤ Y.length := by
  intro t
  obtain ⟨u,hu⟩ := ClassVector.code_surjective 3 n ⟨i,hi⟩
  have code : u.code.val = i := congrArg Fin.val hu
  rw [← code,layers_lookup_suffix (by decide) _ u k hk,FiniteTable.lookup_suffixSums]
  apply (prefix_le_report _ _ _).trans
  rw [show FiniteTable.dominanceSum (counts t) u = (tableReport t u).length from (length_tableReport t u).symm]
  have unique := (packedQuery_correct (InternalWork.occurrenceRecords Y category) u
    (InternalWork.occurrenceRecords_unique Y category)).1.length_le_card
  simpa only [buildPackedRecordQueryTree,query_buildPackedQueryTree,Fintype.card_fin] using unique

/-- Once the stable histogram and its buckets have been filled, the actual
layer-building instructions establish the complete representation required
by occurrence_steps. Every count bound here follows from distinct right IDs. -/
theorem build_occurrence_steps {α : Type} {n} (Y : Moments.OccurrenceList α)
    (category : α → Fin n → Fin 3) (w : Window) (m : Memory) (base starts ids rows rowWords : ℕ) :
    let a := Lookup.Arena.mk (3^n) starts ids rows rowWords Y.length
    let C := 3^n
    let t := histogram (InternalWork.occurrenceRecords Y category)
    m 60 = starts → starts = base+(n+1)*C → m 42 = C → m 40 = n → m 12 = 0 → m 13 = 1 → m 15 = 3 →
    256 < base → starts ≤ w.hi → starts ≤ ids → Y.length ≤ w.hi →
    Reads m (base+n*C) C (tableValues (counts t)) → Buckets a m t 0 →
    ∃ z k, Steps w Machine.buildLayers m z k ∧ k ≤ n*(15*C+12)+6 ∧
      SameOutside (tableWrites base n C) m z ∧ Lookup.Stored a z (InternalWork.occurrenceTable Y category) base 0 := by
  intro a C t top address pitch dim zero one three high room sep size hist bucket
  have bounded := fun j hj i hi => (occurrence_bound Y category j hj i hi).trans size
  obtain ⟨z,k,run,cost,frame,produced⟩ := build_steps (n := n) (C := C) (base := base) (tableValues (counts t)) (top.trans (congrArg Nat.cast address))
    pitch dim zero one three high (address ▸ room) rfl hist bounded
  have survive (j : ℕ) (hj : starts ≤ j) : z j = m j := frame j (by
    simp only [tableWrites,bankCells,cellRange,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,not_or,
      show ctl = 256 by rfl]
    have boundary : base+n*C ≤ starts := by
      rw [address,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.le_add_right _ _
    have after := boundary.trans hj
    omega)
  refine ⟨z,k,run,cost,frame,?_⟩
  change Lookup.Stored a z (buildPackedQueryTree t) base 0
  apply stored_of_rows (a := a) (m := z) t base 0
  · intro j hj i hi
    exact ⟨by simpa using produced j hj i hi,occurrence_bound Y category j hj i hi⟩
  · intro b
    obtain ⟨start,head,len,values⟩ := bucket b
    exact ⟨start,(survive _ (by change starts ≤ starts+_; omega)).trans head,len,
      fun i => (survive _ (by change starts ≤ ids+_; omega)).trans (values i)⟩

end LinftySVP.Layered.Main.Impl.Merge.Layers
