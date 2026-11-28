import LinftySVP.Layered.Impl.Merge.Words

/-! The actual rank lookup in contiguous suffix-count layers and a stable
bucket array. The physical proof uses one three-way descent per coordinate,
then reads one original occurrence ID and obtains its vector address. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Lookup
open Algorithm Structured Kit Search

/-- The pitch is the full ternary-key capacity at every depth. -/
structure Arena where
  pitch : ℕ
  offsets : ℕ
  ids : ℕ
  rows : ℕ
  rowWords : ℕ
  nRight : ℕ

def Arena.Fits (a : Arena) (w : Window) : Prop :=
  256 < a.offsets ∧ a.offsets+a.pitch ≤ w.hi ∧ 256 < a.ids ∧ a.ids+a.nRight ≤ w.hi ∧
    a.rows+a.nRight*a.rowWords ≤ w.hi ∧ a.rowWords ≤ w.hi

/-- Count cells for the prefix are addressed by the remaining upper-bound
code. At a leaf, start and rank address the original occurrence in the ID array. -/
def Stored (a : Arena) (m : Memory) : {n : ℕ} → PackedQueryTree (Fin a.nRight) 3 n → ℕ → ℕ → Prop
  | 0, bucket, layer, offset =>
    (m (layer+offset) = bucket.length ∧ bucket.length ≤ a.nRight) ∧
    ∃ start : ℕ, m (a.offsets+offset) = start ∧ start+bucket.length ≤ a.nRight ∧
      ∀ i : Fin bucket.length, m (a.ids+(start+i.val)) = (bucket[i.val].val : ℕ)
  | n+1, (counts,children), layer, offset =>
    (∀ u : ClassVector 3 (n+1), m (layer+offset+u.code.val) = (counts[u.code.val] : ℕ) ∧
      counts[u.code.val] ≤ a.nRight) ∧
    ∀ i : Fin 3, Stored a m children[i.val] (layer+a.pitch) (offset+i.val*3^n)

private theorem readCount {a m n t layer offset} (st : @Stored a m n t layer offset) (u : ClassVector 3 n) :
    m (layer+offset+u.code.val) = (Table.count t u : ℕ) ∧ Table.count t u ≤ a.nRight := by
  cases u with
  | nil => simpa [Table.count,ClassVector.code] using st.1
  | cons h tl => obtain ⟨counts,children⟩ := t; exact st.1 (.cons h tl)

private def scratch : Finset ℕ := Finset.Ico 110 119 ∪ {ctl}

private theorem narrow : Rank.scratch ⊆ scratch := by decide
private theorem highCell {m z : Memory} (same : SameOutside scratch m z) {i : ℕ} (hi : 256 < i) :
    z i = m i := same _ (by simp [scratch,show ctl = 256 by rfl]; omega)

private theorem ctlFrame (m : Memory) : SameOutside scratch m (m.update ctl 1) := by
  intro i hi
  have h : i ≠ ctl := by intro eq; subst i; simp [scratch] at hi
  simp [Finsupp.update_apply,h]

private structure Cursor (a : Arena) (m : Memory) (n layer offset rank code : ℕ) : Prop where
  one : m 13 = 1
  three : m 15 = 3
  pitch : m 42 = a.pitch
  base : m 110 = layer
  stride : m 111 = (3^n : ℕ)
  prefixOff : m 112 = offset
  rankReg : m 113 = rank
  bound : m 114 = code
  depth : m 115 = n

private structure Leaf (a : Arena) (src : Memory) (id : Fin a.nRight) (m : Memory) : Prop where
  cells : ∃ off rank start : ℕ, off < a.pitch ∧ start+rank < a.nRight ∧
    src (a.offsets+off) = start ∧ src (a.ids+(start+rank)) = (id.val : ℕ) ∧
    m 112 = off ∧ m 113 = rank

local macro "lookup_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,
    scratch,show ctl = 256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | omega | rfl | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

private def headTrace (a : Arena) (n layer code : ℕ) : List Words.Instruction :=
  [.add 110 110 42 layer a.pitch,.div 111 111 15 (3^(n+1)) 3,.mod 114 114 111 code (3^n)]

private theorem head_steps {a w m n layer off k} {b : Fin 3} {u : ClassVector 3 n}
    (h : Cursor a m (n+1) layer off k (ClassVector.cons b u).code.val)
    (room : layer+(n+2)*a.pitch ≤ w.hi) (cap : off+3^(n+1) ≤ a.pitch) (above : 256 < layer) :
    let v := evalBlock Machine.descend m
    Steps w (block Machine.descend) m v 3 ∧ SameOutside scratch m v ∧
    v 110 = (layer+a.pitch : ℕ) ∧ v 111 = (3^n : ℕ) ∧ v 112 = off ∧ v 113 = k ∧ v 114 = u.code.val := by
  obtain ⟨one,three,pitch,base,stride,offset,rank,bound,depth⟩ := h
  let code := (ClassVector.cons b u).code.val
  have codeEq : code = b.val*3^n+u.code.val := rfl
  have powDiv : 3^(n+1)/3 = 3^n := by simp [pow_succ]
  have modEq : code%(3^n) = u.code.val := by simp [codeEq,Nat.add_mod,Nat.mod_eq_of_lt u.code.isLt]
  have sz : code < 3^(n+1) := (.cons b u : ClassVector 3 (n+1)).code.isLt
  have le : 3^n ≤ 3^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have twoLayers : layer+2*a.pitch ≤ w.hi := by
    have := Nat.mul_le_mul_right a.pitch (show 2 ≤ n+2 by omega); omega
  change m 114 = code at bound
  have check : Words.valid w scratch (headTrace a n layer code) m := by
    unfold headTrace; lookup_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) check
  change safeBlock w Machine.descend m at safe
  change writesIn scratch Machine.descend m at writes
  change evalBlock Machine.descend m = Words.replay (headTrace a n layer code) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_,?_,?_,?_⟩
  all_goals rw [state]; unfold headTrace; lookup_words
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.code.isLt)

theorem dec_steps {w : Window} {m : Memory} {n : ℕ}
    (depth : m 115 = (n+1 : ℕ)) (one : m 13 = 1) (reg : ctl < w.hi) (bound : n+1 ≤ w.hi) :
    Steps w (.atom (.sub 115 115 13)) m (m.update 115 n) 1 := by
  have low : 115 < w.hi := (by decide : 115 < 256).trans reg
  have small := Rank.address_word w bound
  have literal := Rank.address_word w (show 1 ≤ w.hi by omega)
  have safe : safeOp w m ((Named.Op.sub (115 : Fin 256) 115 13).lower bank 0) := by
    change (∀ a ∈ [115,115,13], a < _) ∧ ∀ z ∈ [m 115,m 13], bits z ≤ _
    simpa [depth,one,low,show 13 < w.hi by omega] using And.intro small literal
  simpa [Named.Op.lower,bank,Op.eval,depth,one] using
    Steps.atom (.sub (115 : Fin 256) 115 13) (by intro d hd; cases hd) safe

private theorem decFrame (m : Memory) (n : ℕ) : SameOutside scratch m (m.update 115 n) := by
  intro i hi
  have ne : i ≠ 115 := by intro eq; subst i; simp [scratch] at hi
  simp [Finsupp.update_apply,ne]

private theorem loop_steps {a w src m n t layer off k} (id : Fin a.nRight) (u : ClassVector 3 n)
    (st : @Stored a src n t layer off) (ok : Table.select t u k = some id)
    (h : Cursor a m n layer off k u.code.val) (same : SameOutside scratch src m)
    (fit : a.Fits w) (above : 256 < layer) (room : layer+(n+1)*a.pitch ≤ w.hi)
    (cap : off+3^n ≤ a.pitch) (kb : k ≤ w.hi) (nb : n ≤ w.hi) :
    ∃ z j, Steps w (Machine.countdown 115 Machine.selectBody) m z j ∧ j ≤ 24*n+3 ∧
      SameOutside scratch m z ∧ Leaf a src id z := by
  induction u generalizing m layer off k with
  | nil =>
    obtain ⟨len,start,hs,roomS,ids⟩ := st
    change t[k]? = some id at ok
    obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp ok
    let i : Fin t.length := ⟨k,hk⟩
    have idCell := ids i
    change src (a.ids+(start+k)) = (t[k].val : ℤ) at idCell
    rw [eq] at idCell
    have dp := h.depth
    change m 115 = 0 at dp
    have reg : ctl < w.hi := by change 256 < _; omega
    have path := Steps.whileDone (m := m) (r := (115 : Fin 256))
      (body := .seq Machine.selectBody (.atom (.sub 115 115 13)))
      (by change ¬0 < m 115; rw [dp]; decide) reg (by change bits (m 115) ≤ _; rw [dp]; exact Nat.zero_le _)
    exact ⟨_,3,path,by decide,ctlFrame _,⟨off,k,start,by simpa using cap,by omega,hs,idCell,
      by simpa [show ctl = 256 by rfl,Finsupp.update_apply] using h.prefixOff,
      by simpa [show ctl = 256 by rfl,Finsupp.update_apply] using h.rankReg⟩⟩
  | @cons n b u ih =>
    obtain ⟨counts,children⟩ := t
    let c (i : Fin 3) := Table.count children[i.val] u
    let choice := Table.child k (c 0) (c 1)
    have sub (i : Fin 3) := st.2 i
    have read (i : Fin 3) := readCount (sub i) u
    have pow : 3^(n+1) = 3^n*3 := pow_succ _ _
    have levelRoom : layer+a.pitch+(n+1)*a.pitch ≤ w.hi := by
      rw [show n+1+1 = (n+1)+1 by rfl,Nat.succ_mul] at room
      omega
    have rowRoom : layer+a.pitch+a.pitch ≤ w.hi := by
      exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left a.pitch (Nat.succ_pos n)) _).trans levelRoom
    have pitchOK : a.pitch ≤ w.hi := by omega
    have rightOK : a.nRight ≤ w.hi := by have := fit.2.2.2.1; omega
    have reg : ctl < w.hi := by change 256 < _; omega
    let v := evalBlock Machine.descend m
    obtain ⟨head,frame,hb,hs,ho,hk,ht⟩ := head_steps h room cap above
    have hi (i : Fin 3) : 256 < layer+a.pitch+(off+i.val*3^n)+u.code.val := by omega
    have mem (i : Fin 3) := (highCell (same.trans frame) (hi i)).trans (read i).1
    have access : layer+a.pitch+off+u.code.val+3^n < w.hi := by
      have tail := u.code.isLt; omega
    have cell0 : v (layer+a.pitch+off+u.code.val) = c 0 := by simpa [v,c] using mem 0
    have cell1 : v (layer+a.pitch+off+u.code.val+3^n) = c 1 := by
      simpa [v,c,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using mem 1
    obtain ⟨z,j,branch,bound,ef,zo,zk⟩ := Rank.chooseChild_steps
      ⟨hb,hs,ho,hk,ht,cell0,cell1,access,by omega,kb,(read 0).2.trans rightOK,(read 1).2.trans rightOK,reg⟩
      (show 256 < layer+a.pitch by omega)
    have frame' := frame.trans (ef.mono narrow)
    have depth : z 115 = (n+1 : ℕ) := by
      have a := ef 115 (by decide)
      have before : v 115 = m 115 := by simp [v,Machine.descend,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
      exact a.trans (before.trans h.depth)
    have down := dec_steps depth ((frame' 13 (by decide)).trans h.one) reg nb
    have body := (head.seq (branch.seq (Steps.skip w z))).seq down
    let z' := (z.update 115 n).update ctl 1
    have after := frame'.trans ((decFrame z n).trans (ctlFrame _))
    have next : Cursor a z' n (layer+a.pitch) (off+choice.1.val*3^n) choice.2 u.code.val := by
      refine ⟨(after 13 (by decide)).trans h.one,(after 15 (by decide)).trans h.three,
        (after 42 (by decide)).trans h.pitch,?_,?_,?_,?_,?_,?_⟩
      all_goals simp only [z',show ctl = 256 by rfl,Finsupp.update_apply]
      all_goals first
        | exact (ef _ (by decide)).trans hb
        | exact (ef _ (by decide)).trans hs
        | exact zo
        | exact zk
        | exact (ef _ (by decide)).trans ht
        | rfl
    have ci := choice.1.isLt
    have limit := Nat.mul_le_mul_right (3^n) (show choice.1.val+1 ≤ 3 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm 3] at limit
    have rk : choice.2 ≤ k := by unfold choice Table.child; split <;> (try split) <;> simp
    obtain ⟨last,ticks,rest,fuel,unchanged,leaf⟩ := ih (sub choice.1) ok next (same.trans after)
      (by omega) levelRoom (by omega) (rk.trans kb) (by omega)
    have loop := Steps.whileMore (r := (115 : Fin 256)) (m := m)
      (by change 0 < m 115; rw [h.depth]; positivity) reg
      (by change bits (m 115) ≤ _; rw [h.depth]; exact Rank.address_word w nb) body rest
    exact ⟨last,_,loop,by omega,after.trans unchanged,leaf⟩

/-- The registers consumed by selectId. The tree representation is separate
so the caller can reuse it for every rank of every left occurrence. -/
structure Entry (a : Arena) (m : Memory) (n root k code : ℕ) : Prop where
  zero : m 12 = 0
  one : m 13 = 1
  three : m 15 = 3
  dim : m 40 = n
  width : m 41 = a.rowWords
  capacity : m 42 = a.pitch
  rows : m 57 = a.rows
  layers : m 59 = root
  starts : m 60 = a.offsets
  ids : m 61 = a.ids
  bound : m 67 = code
  rankReg : m 69 = k

private def startTrace (a : Arena) (n root k code : ℕ) : List Words.Instruction :=
  [.add 110 59 12 root 0,.add 111 42 12 a.pitch 0,.lit 112 0,.add 113 69 12 k 0,
   .add 114 67 12 code 0,.add 115 40 12 n 0]

private theorem start_steps {w a m n root k} {u : ClassVector 3 n} (e : Entry a m n root k (ClassVector.code (s := 3) u).val)
    (pitch : a.pitch = 3^n) (room : root+(n+1)*a.pitch ≤ w.hi)
    (above : 256 < root) (kb : k ≤ w.hi) (nb : n ≤ w.hi) :
    let v := evalBlock Machine.selectStart m
    Steps w (block Machine.selectStart) m v 6 ∧ SameOutside scratch m v ∧ Cursor a v n root 0 k u.code.val := by
  obtain ⟨zero,one,three,dim,vec,capacity,rows,layers,starts,ids,bound,rank⟩ := e
  have pr : a.pitch ≤ (n+1)*a.pitch := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have sz := u.code.isLt
  have check : Words.valid w scratch (startTrace a n root k u.code.val) m := by
    unfold startTrace; lookup_words
  obtain ⟨safe,writes,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) check
  change safeBlock w Machine.selectStart m at safe
  change writesIn scratch Machine.selectStart m at writes
  change evalBlock Machine.selectStart m = Words.replay (startTrace a n root k u.code.val) m at state
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_⟩
  constructor <;> rw [state] <;> unfold startTrace <;> lookup_words

private def leafTrace (a : Arena) (off start rank id : ℕ) : List Words.Instruction :=
  [.add 116 60 112 a.offsets off,.load 116 116 (a.offsets+off) start,
   .add 116 116 113 start rank,.add 116 61 116 a.ids (start+rank),
   .load 116 116 (a.ids+(start+rank)) id,.mul 116 116 41 id a.rowWords,
   .add 70 57 116 a.rows (id*a.rowWords)]

def writes : Finset ℕ := insert 70 scratch

private theorem read_steps {w a src v n root k code} {id : Fin a.nRight} (e : Entry a src n root k code)
    (fit : a.Fits w) (same : SameOutside scratch src v) (leaf : Leaf a src id v) :
    let z := evalBlock Machine.readId v
    Steps w (block Machine.readId) v z 7 ∧ SameOutside writes v z ∧ z 70 = (a.rows+id.val*a.rowWords : ℕ) := by
  obtain ⟨po,eo,pi,ei,rv,ww⟩ := fit
  obtain ⟨off,rank,start,ofb,rkb,ss,stored,offReg,rankReg⟩ := leaf.cells
  have startCell := (highCell same (show 256 < a.offsets+off by omega)).trans ss
  have idCell := (highCell same (show 256 < a.ids+(start+rank) by omega)).trans stored
  have offsets := (same 60 (by decide)).trans e.starts
  have ids := (same 61 (by decide)).trans e.ids
  have words := (same 41 (by decide)).trans e.width
  have rows := (same 57 (by decide)).trans e.rows
  have idb := id.isLt
  have rel := Nat.mul_le_mul_right a.rowWords idb.le
  have check : Words.valid w writes (leafTrace a off start rank id.val) v := by
    unfold leafTrace writes; lookup_words
  obtain ⟨safe,fr,state⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) check
  change safeBlock w Machine.readId v at safe
  change writesIn writes Machine.readId v at fr
  change evalBlock Machine.readId v = Words.replay (leafTrace a off start rank id.val) v at state
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by rw [state]; unfold leafTrace; lookup_words⟩

/-- Complete physical rank selection, from the initialized outer registers to
the address of the right occurrence. No word outside the listed scratch and the
right-pointer register changes. Each Steps path includes placed time and prefix bounds. -/
theorem selectId_steps {a w m n t root k} (id : Fin a.nRight) (u : ClassVector 3 n)
    (st : @Stored a m n t root 0) (item : Table.select t u k = some id)
    (e : Entry a m n root k u.code.val) (pitch : a.pitch = 3^n) (fit : a.Fits w)
    (above : 256 < root) (room : root+(n+1)*a.pitch ≤ w.hi) (kb : k ≤ w.hi) :
    ∃ z j, Steps w Machine.selectId m z j ∧ j ≤ 24*n+16 ∧ SameOutside writes m z ∧
      z 70 = (a.rows+id.val*a.rowWords : ℕ) := by
  have pr := Nat.le_mul_of_pos_left a.pitch (Nat.succ_pos n)
  have nb : n ≤ w.hi := by
    have small := Nat.lt_two_pow_self (n := n)
    have big := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    change a.pitch ≤ (n+1)*a.pitch at pr
    omega
  obtain ⟨f,ff,cursor⟩ := start_steps (u := u) e pitch room above kb nb
  obtain ⟨v,j,loop,limit,frame,leaf⟩ := loop_steps id u st item cursor ff fit above room (by omega) kb nb
  obtain ⟨read,fr,out⟩ := read_steps e fit (ff.trans frame) leaf
  exact ⟨_,_,f.seq (loop.seq (read.seq (Steps.skip w _))),by omega,
    ((ff.trans frame).mono (Finset.subset_insert _ _)).trans fr,out⟩

/-- The specified rank is the one in the frozen per-left query. Equal values
may have different right IDs and therefore resolve to different addresses. -/
theorem occurrence_steps {α : Type} {n} (Y : Moments.OccurrenceList α) (category : α → Fin n → Fin 3)
    (x : α) (k : ℕ) (id : Y.ID) (atRank : (InternalWork.queryIds Y category x)[k]? = some id)
    (w : Window) (m : Memory) (root starts ids rows rowWords : ℕ)
    : let a := Arena.mk (3^n) starts ids rows rowWords Y.length
      Stored a m (InternalWork.occurrenceTable Y category) root 0 →
      Entry a m n root k (InternalWork.queryBounds category x).code.val →
      a.Fits w → 256 < root → root+(n+1)*a.pitch ≤ w.hi →
      ∃ z j, Steps w Machine.selectId m z j ∧ j ≤ 24*n+16 ∧ SameOutside writes m z ∧
        z 70 = (rows+id.val*rowWords : ℕ) := by
  intro a st e fit above room
  have hi := (List.getElem?_eq_some_iff.mp atRank).1
  rw [← Table.occurrence_count Y category x] at hi
  have read := (Table.occurrence_lookup Y category x k).trans atRank
  rw [Table.lookup,ite_eq_left hi] at read
  exact selectId_steps id _ st read e rfl fit above room
    (hi.le.trans ((readCount st _).2.trans ((Nat.le_add_left ..).trans fit.2.2.2.1)))

end LinftySVP.Layered.Main.Impl.Merge.Lookup
