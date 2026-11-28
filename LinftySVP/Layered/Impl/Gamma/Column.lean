import LinftySVP.Layered.Impl.Gamma.Row

/-! Replace the pivot column in place, leaving every other column and the
digit buffer intact. A row's original entries are read before its pivot pair
is overwritten. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Column

open Algorithm Structured Kit

structure Data (n : ℕ) where
  basis : RationalBasis n
  u : Fin n → ℕ
  pivot : Fin n
  addr : ℕ
  digits : ℕ
  p : ℕ
  coeff : ℤ

def Data.slot {n : ℕ} (d : Data n) (i j : ℕ) := d.addr + 2*n*i + 2*j

def Data.row {n : ℕ} (d : Data n) (i : Fin n) : Row.Data where
  length := n
  basis := d.slot i.val 0
  digits := d.digits
  p := d.p
  coeff := d.coeff
  entry j := if h : j < n then d.basis i ⟨j,h⟩ else 0
  digit j := if h : j < n then d.u ⟨j,h⟩ else 0

def Data.entry {n : ℕ} (d : Data n) (i j : Fin n) (done : ℕ) : ℚ :=
  if i.val < done ∧ j = d.pivot then (d.row i).value n / (d.p : ℚ) else d.basis i j

def Data.matrix {n : ℕ} (d : Data n) : RationalBasis n := fun i j => d.entry i j n

structure Room {n : ℕ} (d : Data n) (w : Window) : Prop where
  above : 256 < d.addr
  disjoint : d.addr+2*n*n ≤ d.digits
  last : d.digits+n ≤ w.hi

private theorem Room.ctl {n : ℕ} {d : Data n} {w : Window} (h : Room d w) : Main.ctl < w.hi := by
  change 256 < w.hi
  have := h.above
  have := h.disjoint
  have := h.last
  omega

private theorem Room.word {n : ℕ} {d : Data n} {w : Window} (_h : Room d w) {i : ℕ} (hi : i ≤ w.hi) :
    addressBits i ≤ (w.env 0).width := by
  change i.size ≤ w.width + (max w.hi 0).size + 2
  have := Nat.size_le_size hi
  simp
  omega

theorem slot_bounds {n : ℕ} (d : Data n) (i j : Fin n) :
    d.addr ≤ d.slot i.val j.val ∧
      d.slot i.val j.val+1 < d.addr+2*n*(i.val+1) := by
  simp only [Data.slot, Nat.mul_succ]
  omega

theorem slot_end {n : ℕ} (d : Data n) (i j : Fin n) :
    d.slot i.val j.val+1 < d.addr+2*n*n := by
  exact (slot_bounds d i j).2.trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt i.isLt)) _)

private theorem different_slots {n : ℕ} (d : Data n) {i j r s : Fin n}
    (different : i ≠ r ∨ j ≠ s) :
    d.slot i.val j.val+1 < d.slot r.val s.val ∨
      d.slot r.val s.val+1 < d.slot i.val j.val := by
  rcases lt_trichotomy i.val r.val with hr | hr | hr
  · apply Or.inl
    refine (slot_bounds d i j).2.trans_le ?_
    have h := Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt hr)
    simp only [Nat.succ_eq_add_one] at h
    unfold Data.slot
    omega
  · have e : i = r := Fin.ext hr
    subst r
    unfold Data.slot
    omega
  · apply Or.inr
    refine (slot_bounds d r s).2.trans_le ?_
    have h := Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt hr)
    simp only [Nat.succ_eq_add_one] at h
    unfold Data.slot
    omega

structure Packet {n : ℕ} (d : Data n) (m : Memory) (done : ℕ) : Prop where
  numerator : ∀ i j : Fin n, m (d.slot i.val j.val) = (d.entry i j done).num
  denominator : ∀ i j : Fin n, m (d.slot i.val j.val+1) = (d.entry i j done).den
  digits : ∀ i : Fin n, m (d.digits+i.val) = d.u i

structure Cursor {n : ℕ} (d : Data n) (m : Memory) (done : ℕ) : Prop where
  data : Packet d m done
  dim : m 5 = n
  p : m 6 = d.p
  one : m 9 = 1
  zero : m 10 = 0
  stride : m 12 = ((2*n : ℕ) : ℤ)
  coefficient : m 13 = d.coeff
  digits : m 15 = d.digits
  offset : m 18 = ((2*d.pivot.val : ℕ) : ℤ)
  left : m 19 = ((n-done : ℕ) : ℤ)
  row : m 61 = (d.slot done 0 : ℤ)

def storePair : Ops :=
  [.add 76 61 18, .store 76 22, .add 76 76 9, .store 76 23,
    .add 61 61 12, .sub 19 19 9]

def body : Text := .seq Row.code (block storePair)
def code : Text := .whilePos 19 body

def storeWrites (ptr : ℕ) : Finset ℕ := {76,61,19,ctl,ptr,ptr+1}
def initWrites : Finset ℕ := {11,12,13,18,19,61}
def writes {n : ℕ} (d : Data n) : Finset ℕ :=
  Row.writes ∪ ((initWrites ∪ {76,ctl}) ∪ Finset.Ico d.addr (d.addr+2*n*n))

private theorem row_room {n : ℕ} {d : Data n} {w : Window} (h : Room d w) (i : Fin n) :
    Row.Room (d.row i) w := by
  have line := Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.succ_eq_add_one] at line
  obtain ⟨above,disjoint,last⟩ := h
  constructor
  all_goals simp only [Data.row, Data.slot, Nat.mul_zero, Nat.add_zero]
  · omega
  · omega
  · have e : 2*n*(i.val+1) = 2*n*i.val+2*n := Nat.mul_succ ..
    omega
  · exact last

private theorem row_reads {n : ℕ} {d : Data n} {m : Memory} (i : Fin n) (h : Cursor d m i.val) :
    Row.Reads (d.row i) m := by
  refine ⟨h.dim,h.p,h.one,h.zero,h.coefficient,h.digits,h.row,?_,?_,?_⟩
  · intro j hj
    have q : (d.row i).entry j = d.basis i ⟨j,hj⟩ := dite_eq_left hj
    change m ((d.row i).basis+2*j) = ((d.row i).entry j).num
    rw [q]
    simpa only [Data.row, Data.slot, Nat.mul_zero, Nat.add_zero] using
      (show m (d.slot i.val j) = (d.basis i ⟨j,hj⟩).num from by
        simpa [Data.entry] using h.data.numerator i ⟨j,hj⟩)
  · intro j hj
    have q : (d.row i).entry j = d.basis i ⟨j,hj⟩ := dite_eq_left hj
    change m ((d.row i).basis+2*j+1) = (((d.row i).entry j).den : ℤ)
    rw [q]
    simpa only [Data.row, Data.slot, Nat.mul_zero, Nat.add_zero] using
      (show m (d.slot i.val j+1) = ((d.basis i ⟨j,hj⟩).den : ℤ) from by
        simpa [Data.entry] using h.data.denominator i ⟨j,hj⟩)
  · intro j hj
    have val : (d.row i).digit j = d.u ⟨j,hj⟩ := dite_eq_left hj
    change m (d.digits+j) = ((d.row i).digit j : ℤ)
    rw [val]
    exact h.data.digits ⟨j,hj⟩

private theorem row_keeps {n : ℕ} {d : Data n} {w : Window} {m u : Memory} {i : ℕ}
    (h : Cursor d m i) (r : Room d w) (same : SameOutside Row.writes m u) : Cursor d u i := by
  have above := r.above
  have buf := r.disjoint
  have outside (j : ℕ) (hj : 256 < j) : j ∉ Row.writes := by
    simp [Row.writes, Row.scanWrites, Arithmetic.normalizationWrites, ReduceBasis.Bezout.writes,
      show ctl = 256 from rfl]
    omega
  have nm (i j : Fin n) := (slot_bounds d i j).1
  refine ⟨⟨fun i j => (same _ (outside _ (by have := nm i j; omega))).trans (h.data.numerator i j),
    fun i j => (same _ (outside _ (by have := nm i j; omega))).trans (h.data.denominator i j),
    fun i => (same _ (outside _ (by omega))).trans (h.data.digits i)⟩,
    (same 5 (by decide)).trans h.dim, (same 6 (by decide)).trans h.p,
    (same 9 (by decide)).trans h.one, (same 10 (by decide)).trans h.zero,
    (same 12 (by decide)).trans h.stride, (same 13 (by decide)).trans h.coefficient,
    (same 15 (by decide)).trans h.digits, (same 18 (by decide)).trans h.offset,
    (same 19 (by decide)).trans h.left, (same 61 (by decide)).trans h.row⟩

private theorem data_after {n : ℕ} {d : Data n} {m v : Memory} {w : Window} (i : Fin n)
    (h : Packet d m i.val) (r : Room d w)
    (same : SameOutside (storeWrites (d.slot i.val d.pivot.val)) m v)
    (num : v (d.slot i.val d.pivot.val) = ((d.row i).value n / (d.p : ℚ)).num)
    (den : v (d.slot i.val d.pivot.val+1) = ((d.row i).value n / (d.p : ℚ)).den) :
    Packet d v (i.val+1) := by
  let pos := d.slot i.val d.pivot.val
  have top := slot_end d i d.pivot
  have base := r.above
  have disj := r.disjoint
  have ready (j : ℕ) (hj : 256 < j) (hn : j ≠ pos) (hd : j ≠ pos+1) :
      j ∉ storeWrites pos := by
    simp [storeWrites, show ctl = 256 from rfl, hn, hd]
    omega
  have unchanged (a b : Fin n) (hne : a ≠ i ∨ b ≠ d.pivot) :
      d.entry a b i.val = d.entry a b (i.val+1) := by
    unfold Data.entry
    rcases hne with ha | hb
    · have hv : a.val ≠ i.val := fun eq => ha (Fin.ext eq)
      have eq : a.val < i.val ↔ a.val < i.val+1 := by omega
      simp only [eq]
    · simp [hb]
  refine ⟨?_,?_,?_⟩
  · intro a b
    by_cases equal : a = i ∧ b = d.pivot
    · obtain ⟨rfl,rfl⟩ := equal
      simpa [Data.entry] using num
    have different : a ≠ i ∨ b ≠ d.pivot := not_and_or.mp equal
    have distinct := different_slots d different
    have low := (slot_bounds d a b).1
    have keep := same _ (ready (d.slot a.val b.val) (by omega)
      (by dsimp [pos]; omega) (by dsimp [pos]; omega))
    exact keep.trans ((h.numerator a b).trans (congrArg Rat.num (unchanged a b different)))
  · intro a b
    by_cases equal : a = i ∧ b = d.pivot
    · obtain ⟨rfl,rfl⟩ := equal
      simpa [Data.entry] using den
    have different : a ≠ i ∨ b ≠ d.pivot := not_and_or.mp equal
    have distinct := different_slots d different
    have low := (slot_bounds d a b).1
    have keep := same _ (ready (d.slot a.val b.val+1) (by omega)
      (by dsimp [pos]; omega) (by dsimp [pos]; omega))
    exact keep.trans ((h.denominator a b).trans (congrArg (fun q : ℚ => (q.den : ℤ))
      (unchanged a b different)))
  · intro j
    exact (same _ (ready (d.digits+j.val) (by omega) (by dsimp [pos]; omega)
      (by dsimp [pos]; omega))).trans (h.digits j)

private theorem store_run {n : ℕ} {d : Data n} {w : Window} {m : Memory} (i : Fin n)
    (cur : Cursor d m i.val) (r : Room d w)
    (num : m 22 = ((d.row i).value n / (d.p : ℚ)).num)
    (den : m 23 = ((d.row i).value n / (d.p : ℚ)).den)
    (numWidth : bits (m 22) ≤ (w.env 0).width) (denWidth : bits (m 23) ≤ (w.env 0).width) :
    let u := evalBlock storePair m
    Steps w (block storePair) m u 6 ∧
      SameOutside (storeWrites (d.slot i.val d.pivot.val)) m (u.update ctl 1) ∧
      Cursor d (u.update ctl 1) (i.val+1) := by
  let ptr := d.slot i.val d.pivot.val
  let row := d.slot i.val 0
  have addr : (row : ℤ) + 2*(d.pivot.val : ℤ) = (ptr : ℤ) := by
    simp [row, ptr, Data.slot]
  have addrNext : ((ptr : ℤ)+1).toNat = ptr+1 := by omega
  have nxtRow : (row : ℤ) + 2*(n : ℤ) = (d.slot (i.val+1) 0 : ℤ) := by
    simp [row, Data.slot, Nat.mul_succ, add_assoc]
  have top := slot_end d i d.pivot
  have low := (slot_bounds d i d.pivot).1
  have rowLow := (slot_bounds d i (⟨0, i.pos⟩ : Fin n)).1
  have rowLe : row ≤ ptr := by dsimp [row,ptr,Data.slot]; omega
  have above := r.above
  have disjoint := r.disjoint
  have final := r.last
  have room := r.ctl
  change 256 < w.hi at room
  have ilt := i.isLt
  have jlt := d.pivot.isLt
  have strideBound : 2*n ≤ 2*n*n := Nat.le_mul_of_pos_right _ (by omega)
  have remaining : bits ((n : ℤ)-(i.val : ℤ)) ≤ (w.env 0).width := by
    rw [show (n : ℤ)-(i.val : ℤ) = ((n-i.val : ℕ) : ℤ) by omega]
    exact r.word (i := n-i.val) (by omega)
  have a := r.word (i := row) (by omega)
  have p := r.word (i := ptr) (by omega)
  have pa : bits ((ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (ptr : ℤ)+1 = (ptr+1 : ℕ) by simp]
    exact r.word (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.word (i := 1) (by omega)
  have far (j : ℕ) (hj : j ≤ 256) : j ≠ ptr ∧ j ≠ ptr+1 := by omega
  have revFar (j : ℕ) (hj : j ≤ 256) : ptr ≠ j ∧ ptr+1 ≠ j := by omega
  have ra : m 61 = (row : ℤ) := cur.row
  have offsets : bits (2 * (d.pivot.val : ℤ)) ≤ (w.env 0).width := by
    rw [show (2 : ℤ) * d.pivot.val = ((2*d.pivot.val : ℕ) : ℤ) by simp]
    exact r.word (i := 2*d.pivot.val) (by omega)
  have strides : bits (2 * (n : ℤ)) ≤ (w.env 0).width := by
    rw [show (2 : ℤ) * n = ((2*n : ℕ) : ℤ) by simp]
    exact r.word (i := 2*n) (by omega)
  have safe : safeBlock w storePair m := by
    simp [storePair, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, cur.one, cur.offset, cur.left, cur.stride,
      ra, addr, addrNext, far, a, p, pa, remaining, offsets, strides, one, numWidth, denWidth]
    omega
  have touched : writesIn (storeWrites ptr) storePair m := by
    simp [storePair, writesIn, storeWrites, Named.Op.lower, bank, Op.writeAddress,
      Op.eval, Finsupp.update_apply, cur.one, cur.offset, ra, addr, addrNext, far]
  have same := (evalBlock_frame touched).update (show ctl ∈ storeWrites ptr by simp [storeWrites]) 1
  have numAt : ((evalBlock storePair m).update ctl 1) ptr = ((d.row i).value n / (d.p : ℚ)).num := by
    simp [storePair, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.offset, cur.left, cur.stride, ra, addr, addrNext, far, revFar, num,
      show ctl = 256 from rfl]
  have denAt : ((evalBlock storePair m).update ctl 1) (ptr+1) = ((d.row i).value n / (d.p : ℚ)).den := by
    simp [storePair, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.offset, cur.left, cur.stride, ra, addr, addrNext, far, revFar, den,
      show ctl = 256 from rfl]
  have keep (j : ℕ) (notReg : j ≠ 76 ∧ j ≠ 61 ∧ j ≠ 19 ∧ j ≠ ctl) (hj : j ≤ 256) :
      ((evalBlock storePair m).update ctl 1) j = m j :=
    same j (by simp [storeWrites, notReg.1, notReg.2.1, notReg.2.2.1, notReg.2.2.2, far j hj])
  refine ⟨Steps.block _ safe, same, data_after i cur.data r same numAt denAt,
    (keep 5 (by decide) (by decide)).trans cur.dim, (keep 6 (by decide) (by decide)).trans cur.p,
    (keep 9 (by decide) (by decide)).trans cur.one, (keep 10 (by decide) (by decide)).trans cur.zero,
    (keep 12 (by decide) (by decide)).trans cur.stride, (keep 13 (by decide) (by decide)).trans cur.coefficient,
    (keep 15 (by decide) (by decide)).trans cur.digits,
    (keep 18 (by decide) (by decide)).trans cur.offset, ?_, ?_⟩
  all_goals simp [storePair, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    cur.one, cur.offset, cur.left, cur.stride, ra, addr, addrNext, far, nxtRow,
    show ctl = 256 from rfl]
  all_goals omega

structure Widths {n : ℕ} (d : Data n) (w : Window) (K : ℕ) : Prop where
  row : ∀ i, Row.Widths (d.row i) w K
  num : ∀ i, bits (d.matrix i d.pivot).num ≤ (w.env 0).width
  den : ∀ i, addressBits (d.matrix i d.pivot).den ≤ (w.env 0).width

private theorem store_subset {n : ℕ} {d : Data n} (i : Fin n) :
    storeWrites (d.slot i.val d.pivot.val) ⊆ writes d := by
  have end' := slot_end d i d.pivot
  have start := (slot_bounds d i d.pivot).1
  intro j hj
  simp only [storeWrites, Finset.mem_insert, Finset.mem_singleton] at hj
  apply Finset.mem_union_right
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [initWrites, show ctl = 256 from rfl]
  all_goals omega

private theorem step {n : ℕ} {d : Data n} {w : Window} {m : Memory} {K : ℕ} (i : Fin n)
    (cur : Cursor d m i.val) (r : Room d w) (h : Widths d w K) (hp : 0 < d.p) :
    ∃ u k, Steps w body m u k ∧ k ≤ 17*n+40+30*K.size ∧
      SameOutside (writes d) m (u.update ctl 1) ∧ Cursor d (u.update ctl 1) (i.val+1) := by
  obtain ⟨v,k,path,count,frame,num,den⟩ := Row.run (row_reads i cur) (row_room r i) (h.row i) hp
  have nw : bits (v 22) ≤ (w.env 0).width := by
    rw [num]
    change bits ((d.row i).value n / (d.p : ℚ)).num ≤ _
    simpa [Data.matrix,Data.entry,i.isLt] using h.num i
  have dw : bits (v 23) ≤ (w.env 0).width := by
    rw [den]
    change addressBits ((d.row i).value n / (d.p : ℚ)).den ≤ _
    simpa [Data.matrix,Data.entry,i.isLt] using h.den i
  obtain ⟨store,keep,out⟩ := store_run i (row_keeps cur r frame) r num den nw dw
  have size := Nat.size_le_size (h.row i).numerator
  refine ⟨_, k+6, path.seq store, ?_, ?_, out⟩
  · change k ≤ 17*n+34+30*((d.row i).raw n).1.natAbs.size at count
    change ((d.row i).raw n).1.natAbs.size ≤ K.size at size
    omega
  · exact (frame.mono Finset.subset_union_left).trans (keep.mono (store_subset i))

private theorem control_post {n : ℕ} {d : Data n} {w : Window} {m : Memory}
    (cur : Cursor d m n) (r : Room d w) : Cursor d (m.update ctl 1) n := by
  have ab := r.above
  have room := r.disjoint
  have low (i j : Fin n) := (slot_bounds d i j).1
  have same (j : ℕ) (hj : 256 < j) : (m.update ctl 1) j = m j := by
    simp [show ctl = 256 from rfl, show j ≠ 256 by omega]
  refine ⟨⟨fun i j => (same _ (by have := low i j; omega)).trans (cur.data.numerator i j),
      fun i j => (same _ (by have := low i j; omega)).trans (cur.data.denominator i j),
      fun i => (same _ (by omega)).trans (cur.data.digits i)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, cur.dim, cur.p, cur.one,
    cur.zero, cur.stride, cur.coefficient, cur.digits, cur.offset, cur.left, cur.row]

private theorem loop {n : ℕ} {d : Data n} {w : Window} {K : ℕ} (r : Room d w) (h : Widths d w K)
    (hp : 0 < d.p) :
    ∀ left j, j+left = n → ∀ m, Cursor d m j →
      ∃ u k, Steps w code m u k ∧ k ≤ left*(17*n+43+30*K.size)+3 ∧
        SameOutside (writes d) m u ∧ Cursor d u n := by
  intro left
  induction left with
  | zero =>
    intro j eq m c
    have end' : j = n := by omega
    subst j
    have word : bits (m 19) ≤ (w.env 0).width := by simp [c.left, show bits (0 : ℤ) = 0 from rfl]
    exact ⟨_,3,Steps.whileDone (by simp [c.left]) r.ctl word,by simp,
      (SameOutside.refl _ _).update (by simp [writes, show ctl = 256 from rfl]) 1,control_post c r⟩
  | succ left ih =>
    intro j eq m c
    have pos : 0 < m 19 := by rw [c.left]; omega
    have word : bits (m 19) ≤ (w.env 0).width := by
      rw [c.left]
      exact r.word (by have := r.last; omega)
    obtain ⟨u,k,path,bound,frame,after⟩ := step ⟨j,(by omega)⟩ c r h hp
    obtain ⟨v,k',rest,bound',frame',final⟩ := ih (j+1) (by omega) _ after
    refine ⟨v,1+k+2+k',Steps.whileMore (r := (19 : Fin 256)) pos r.ctl word path rest, ?_,
      frame.trans frame',final⟩
    rw [Nat.succ_mul]
    omega

theorem run {n : ℕ} {d : Data n} {w : Window} {m : Memory} {K : ℕ}
    (cur : Cursor d m 0) (r : Room d w) (width : Widths d w K) (hp : 0 < d.p) :
    ∃ u k, Steps w code m u k ∧ k ≤ n*(17*n+43+30*K.size)+3 ∧
      SameOutside (writes d) m u ∧ Packet d u n := by
  obtain ⟨u,k,path,count,frame,out⟩ := loop r width hp n 0 (by simp) m cur
  exact ⟨u,k,path,count,frame,out.data⟩

def init : Ops :=
  [.const 11 2, .mul 12 5 11, .add 13 34 10,
    .mul 18 17 11, .add 19 5 10, .add 61 0 11]

theorem init_run {n : ℕ} {d : Data n} {w : Window} {m : Memory}
    (data : Packet d m 0) (r : Room d w) (basis : d.addr = w.ptr+2)
    (base : m 0 = w.ptr) (dim : m 5 = n) (p : m 6 = d.p)
    (one : m 9 = 1) (zero : m 10 = 0) (digits : m 15 = d.digits)
    (j : m 17 = (d.pivot.val : ℤ)) (c : m 34 = d.coeff)
    (cWidth : bits d.coeff ≤ (w.env 0).width) :
    let u := evalBlock init m
    Steps w (block init) m u 6 ∧ SameOutside (writes d) m u ∧ Cursor d u 0 := by
  have reg := r.ctl
  change 256 < w.hi at reg
  have room := r.last
  have disj := r.disjoint
  have above := r.above
  have ni := d.pivot.isLt
  have wi := r.word (i := d.pivot.val) (by omega)
  have wb := r.word (i := w.ptr) (by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := r.word (i := 2) (by omega)
  have safe : safeBlock w init m := by
    simp [init, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      Finsupp.update_apply, memoryAddresses, operands, base,dim,zero,j,c,cWidth,
      (r.word (i := n) (by omega)),wi,wb,two,show bits (0 : ℤ) = 0 from rfl]
    omega
  have touched : writesIn initWrites init m := by
    simp [initWrites, init, writesIn, Named.Op.lower, bank, Op.writeAddress]
  have frame := evalBlock_frame touched
  have out (a : ℕ) (ha : 256 < a) : evalBlock init m a = m a := frame a (by simp [initWrites]; omega)
  have low (i j : Fin n) := (slot_bounds d i j).1
  have entered : Packet d (evalBlock init m) 0 :=
    ⟨fun i j => (out _ (by have := low i j; omega)).trans (data.numerator i j),
      fun i j => (out _ (by have := low i j; omega)).trans (data.denominator i j),
      fun i => (out _ (by omega)).trans (data.digits i)⟩
  refine ⟨Steps.block _ safe, frame.mono ?_, entered, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_right)
  all_goals simp [init, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    base, dim, p, one, zero, digits, j, c, basis, Data.slot]
  all_goals ring

end LinftySVP.Layered.Main.Impl.Gamma.Column
