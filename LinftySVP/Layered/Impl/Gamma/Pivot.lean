import LinftySVP.Layered.Impl.ReduceBasis.Bezout

/-! Find the first nonzero digit and compute the model's Bézout coefficient. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Pivot

open Algorithm Structured Kit Model

theorem first {n : ℕ} {u : Fin n → ℕ} {j : Fin n} (hj : Model.pivot u = some j) :
    0 < u j ∧ ∀ i : Fin n, i.val < j.val → u i = 0 := by
  obtain ⟨pos, k, hk, eq, earlier⟩ :=
    List.find?_eq_some_iff_getElem.mp hj
  have key : k = j.val := by
    simpa using congrArg Fin.val eq
  refine ⟨Nat.pos_of_ne_zero (by simpa using pos), fun i hi => ?_⟩
  simpa using earlier i.val (by omega)

theorem exists_pivot {n : ℕ} {u : Fin n → ℕ} (hu : u ≠ 0) :
    ∃ j, Model.pivot u = some j := by
  cases eq : Model.pivot u with
  | some j => exact ⟨j, rfl⟩
  | none =>
    apply (hu ?_).elim
    funext i
    simpa using List.find?_eq_none.mp eq i (by simp)

def init : Ops :=
  [.const 17 0, .add 52 15 10, .load 20 52, .sub 53 9 20]

def next : Ops :=
  [.add 17 17 9, .add 52 52 9, .load 20 52, .sub 53 9 20]

def scan : Text := .seq (block init) (.whilePos 53 (block next))
def scanWrites : Finset ℕ := {17,20,52,53,ctl}

structure Table {n : ℕ} (m : Memory) (base : ℕ) (u : Fin n → ℕ) : Prop where
  zero : m 10 = 0
  one : m 9 = 1
  ptr : m 15 = base
  digits : ∀ i : Fin n, m (base+i.val) = (u i : ℤ)

private theorem tableAfter {n base : ℕ} {u : Fin n → ℕ} {m t : Memory}
    (old : Table m base u) (frame : SameOutside scanWrites m t) (above : 256 < base) :
    Table t base u := by
  refine ⟨(frame 10 (by decide)).trans old.zero, (frame 9 (by decide)).trans old.one,
    (frame 15 (by decide)).trans old.ptr, fun i => (frame _ ?_).trans (old.digits i)⟩
  simp [scanWrites, show ctl = 256 from rfl]; omega

structure Cursor {n : ℕ} (m : Memory) (base : ℕ) (u : Fin n → ℕ) (i : Fin n) : Prop where
  table : Table m base u
  index : m 17 = (i.val : ℤ)
  pointer : m 52 = ((base+i.val : ℕ) : ℤ)
  digit : m 20 = (u i : ℤ)
  guard : m 53 = 1-(u i : ℤ)

private theorem addrWidth {w : Window} {i : ℕ} (hi : i ≤ w.hi) :
    addressBits i ≤ (w.env 0).width := by
  change i.size ≤ w.width + (max w.hi 0).size + 2
  have := Nat.size_le_size hi
  simp
  omega

private theorem init_run {w : Window} {m : Memory} {n p base : ℕ} {u : Fin n → ℕ} (hn : 0 < n)
    (t : Table m base u) (above : 256 < base) (room : base+n ≤ w.hi)
    (vals : ∀ i, u i < p) (width : addressBits p ≤ (w.env 0).width) :
    let v := evalBlock init m
    Steps w (block init) m v 4 ∧ SameOutside scanWrites m v ∧ Cursor v base u ⟨0,hn⟩ := by
  let i : Fin n := ⟨0,hn⟩
  have word : m base = (u i : ℤ) := by simpa [i] using t.digits i
  have bitsU : addressBits (u i) ≤ (w.env 0).width :=
    (Nat.size_le_size (vals i).le).trans width
  have pos : bits (1 : ℤ) ≤ (w.env 0).width := addrWidth (i := 1) (by omega)
  have ptr := addrWidth (w := w) (i := base) (by omega)
  have far (r : ℕ) (hr : r ≤ 256) : base ≠ r := by omega
  have safe : safeBlock w init m := by
    simp [init, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, t.ptr, t.zero, t.one, word,
      pos, ptr, far, bitsU, show bits (0 : ℤ) = 0 from rfl]
    omega
  have touched : writesIn scanWrites init m := by
    simp [writesIn, scanWrites, init, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ⟨tableAfter t (evalBlock_frame touched) above, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [i, init, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    t.ptr, t.zero, t.one, word, far]

private theorem scan_step {w : Window} {m : Memory} {n p base : ℕ} {u : Fin n → ℕ}
    {i : Fin n} (h : i.val+1 < n) (c : Cursor m base u i)
    (above : 256 < base) (room : base+n ≤ w.hi)
    (vals : ∀ j, u j < p) (width : addressBits p ≤ (w.env 0).width) :
    let v := evalBlock next m
    Steps w (block next) m v 4 ∧ SameOutside scanWrites m (v.update ctl 1) ∧
      Cursor (v.update ctl 1) base u ⟨i.val+1,h⟩ := by
  let j : Fin n := ⟨i.val+1,h⟩
  let ptr := base+i.val
  have oldPtr : m 52 = (ptr : ℤ) := c.pointer
  have newPtr : ((ptr : ℤ)+1).toNat = base+j.val := by dsimp [ptr,j]; omega
  have word : m (base+j.val) = (u j : ℤ) := c.table.digits j
  have ai : addressBits i.val ≤ (w.env 0).width := addrWidth (by omega)
  have ap : addressBits ptr ≤ (w.env 0).width := addrWidth (by dsimp [ptr]; omega)
  have ap' : bits ((ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (ptr : ℤ)+1 = ((ptr+1 : ℕ) : ℤ) by simp]
    exact addrWidth (by dsimp [ptr]; omega)
  have data : addressBits (u j) ≤ (w.env 0).width :=
    (Nat.size_le_size (vals j).le).trans width
  have pos : bits (1 : ℤ) ≤ (w.env 0).width := addrWidth (i := 1) (by omega)
  have far (r : ℕ) (hr : r ≤ 256) : base+j.val ≠ r := by omega
  have safe : safeBlock w next m := by
    simp [next, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, c.table.one, c.index, oldPtr, newPtr, far, word,
      ai, ap, ap', data, pos]
    all_goals dsimp [ptr,j] at *
    all_goals omega
  have touched : writesIn scanWrites next m := by
    simp [next, writesIn, scanWrites, Named.Op.lower, bank, Op.writeAddress]
  have same := (evalBlock_frame touched).update (show ctl ∈ scanWrites by simp [scanWrites]) 1
  have newAddr : ((base : ℤ)+((i.val : ℤ)+1)).toNat = base+j.val := by dsimp [j]; omega
  refine ⟨Steps.block _ safe, same, ⟨tableAfter c.table same above, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [next, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    c.table.one, c.index, oldPtr, newAddr, far, word, show ctl = 256 from rfl, ptr, add_assoc]
  all_goals rfl

private theorem loop {w : Window} {n p base : ℕ} {u : Fin n → ℕ} {j : Fin n}
    (hj : Model.pivot u = some j) (above : 256 < base) (room : base+n ≤ w.hi)
    (vals : ∀ i, u i < p) (width : addressBits p ≤ (w.env 0).width) :
    ∀ left (i : Fin n), i.val+left = j.val → ∀ m, Cursor m base u i →
      ∃ t, Steps w (.whilePos 53 (block next)) m t (7*left+3) ∧
        SameOutside scanWrites m t ∧ Cursor t base u j := by
  obtain ⟨jp, earlier⟩ := first hj
  have space : ctl < w.hi := by change 256 < w.hi; omega
  intro left
  induction left with
  | zero =>
    intro i eq m c
    have same : i = j := Fin.ext (by omega)
    subst i
    have off : ¬0 < m 53 := by rw [c.guard]; omega
    have word : bits (m 53) ≤ (w.env 0).width := by
      rw [c.guard]
      exact (Nat.size_le_size (show (1-(u j : ℤ)).natAbs ≤ p by have := vals j; omega)).trans width
    have frame := (SameOutside.refl scanWrites m).update (show ctl ∈ scanWrites by simp [scanWrites]) 1
    refine ⟨_, Steps.whileDone off space word, frame, tableAfter c.table frame above, ?_, ?_, ?_, ?_⟩
    all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, c.index, c.pointer, c.digit, c.guard]
  | succ left ih =>
    intro i eq m c
    have guard : m 53 = 1 := by simp [c.guard,(earlier i (by omega))]
    have word : bits (m 53) ≤ (w.env 0).width := guard ▸ addrWidth (i := 1) (by omega)
    have k : i.val+1 < n := by have := j.isLt; omega
    obtain ⟨part, same, advance⟩ := scan_step k c above room vals width
    obtain ⟨t, rest, frame, out⟩ := ih ⟨i.val+1,k⟩ (by simp; omega) _ advance
    have path := Steps.whileMore (r := (53 : Fin 256)) (by simp [guard]) space word part rest
    exact ⟨t, by rwa [show 7*(left+1)+3 = 1+4+2+(7*left+3) by rw [Nat.mul_succ]; omega],
      same.trans frame, out⟩

/-- Returns the first nonzero index in 17 and its original digit in 20. -/
theorem scan_run {w : Window} {m : Memory} {n p base : ℕ} {u : Fin n → ℕ} {j : Fin n}
    (hj : Model.pivot u = some j) (t : Table m base u) (above : 256 < base) (room : base+n ≤ w.hi)
    (vals : ∀ i, u i < p) (width : addressBits p ≤ (w.env 0).width) :
    ∃ v, Steps w scan m v (7*j.val+7) ∧ SameOutside scanWrites m v ∧ Cursor v base u j := by
  have hn : 0 < n := j.pos
  obtain ⟨setup, same, ready⟩ := init_run hn t above room vals width
  obtain ⟨v, rest, frame, out⟩ := loop hj above room vals width j.val ⟨0,hn⟩ (by simp) _ ready
  refine ⟨v, ?_, same.trans frame, out⟩
  rw [scan, show 7*j.val+7 = 4+(7*j.val+3) by omega]
  exact setup.seq rest

/-- Feed the selected digit and the modulus to the same extended gcd
recursion that defines the inverse on `ZMod p`. -/
def code : Text :=
  .seq scan (.seq (block [.add 21 6 10]) ReduceBasis.Bezout.code)

def writes : Finset ℕ := scanWrites ∪ (insert 21 ReduceBasis.Bezout.writes)

theorem run {w : Window} {m : Memory} {n p base : ℕ} {u : Fin n → ℕ} {j : Fin n}
    (hj : Model.pivot u = some j) (t : Table m base u) (modulus : m 6 = p)
    (above : 256 < base) (room : base+n ≤ w.hi)
    (vals : ∀ i, u i < p) (width : addressBits p ≤ (w.env 0).width) :
    ∃ v k, Steps w code m v k ∧ k ≤ 7*j.val+30+30*(u j).size ∧
      SameOutside writes m v ∧ v 17 = (j.val : ℤ) ∧
      v 34 = Nat.gcdA (u j) p ∧ (v 34).natAbs ≤ p := by
  obtain ⟨s, scanPath, sFrame, found⟩ := scan_run hj t above room vals width
  let setup : Ops := [.add 21 6 10]
  let v := evalBlock setup s
  have room' : ctl < w.hi := by change 256 < w.hi; omega
  have modReg := (sFrame 6 (by decide)).trans modulus
  have zeroReg := found.table.zero
  have safe : safeBlock w setup s := by
    simp [setup, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses,
      operands, modReg, zeroReg, width, show bits (0 : ℤ) = 0 from rfl]
    change 256 < w.hi at room'
    omega
  have v20 : v 20 = (u j : ℤ) := by
    simpa [v, setup, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]
      using found.digit
  have v21 : v 21 = (p : ℤ) := by
    simp [v, setup, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, modReg, zeroReg]
  have vd : (u j : ℤ).natAbs ≤ p := by simpa using (vals j).le
  have vp : (p : ℤ).natAbs ≤ p := by simp
  obtain ⟨z, k, endPath, endCount, endFrame, _, left, _, size, _⟩ :=
    ReduceBasis.Bezout.run (w := w) _ _ p v20 v21 vd vp (by have := vals j; omega) room' width
  have touched : writesIn writes setup s := by
    simp [writesIn, writes, setup, Named.Op.lower, bank, Op.writeAddress]
  have v17 : v 17 = (j.val : ℤ) := by
    simpa [v, setup, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]
      using found.index
  refine ⟨z, _, scanPath.seq ((Steps.block setup safe).seq endPath), ?_, ?_,
    (endFrame 17 (by decide)).trans v17, ?_, size⟩
  · change 7*j.val+7+(1+k) ≤ _
    have count : k ≤ 22+30*(u j).size := by simpa using endCount
    omega
  · exact (sFrame.mono Finset.subset_union_left).trans
      ((evalBlock_frame touched).trans (endFrame.mono (Finset.subset_insert ..
        |>.trans Finset.subset_union_right)))
  · simpa [Int.gcdA] using left

end LinftySVP.Layered.Main.Impl.Gamma.Pivot
