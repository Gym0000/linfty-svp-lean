import LinftySVP.Layered.Impl.Merge.KeyRows
import LinftySVP.Layered.Impl.Merge.Layers

/-! Charged left-row search. Every skipped row has an empty compatible-ID list.
A successful exit keeps the same left occurrence and resets its rank to zero. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Seek
open Algorithm Structured Model Kit Search Moments
open Machine (Reg)

def writes : Finset ℕ := Key.keyWrites ∪ {4,55,56,67,68,110,111}
def reports {n} (r : Key.Radius) (Y : OccurrenceList (Vec n)) (x : Vec n) :=
  InternalWork.queryIds Y (ternary r.value) x

def CountRow {n} (r : Key.Radius) (Y : OccurrenceList (Vec n)) (m : Memory) (base : ℕ) :=
  ∀ x : Vec n, m (base+(Key.OfRow true r x).code.val) = ((reports r Y x).length : ℤ)

theorem countRow_of_stored {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    {m base starts ids rows stride}
    (stored : Lookup.Stored ⟨3^n,starts,ids,rows,stride,Y.length⟩ m
      (InternalWork.occurrenceTable Y (ternary r.value)) base 0) : CountRow r Y m base := by
  have first {a : Lookup.Arena} {j} (t : PackedQueryTree (Fin a.nRight) 3 j)
      (u : ClassVector 3 j) (b o : ℕ) (h : Lookup.Stored a m t b o) :
      m (b+o+u.code.val) = (Table.count t u : ℤ) := by
    cases u with
    | nil => simpa [ClassVector.code,Table.count] using h.1.1
    | cons d ds => obtain ⟨v,c⟩ := t; exact (h.1 (.cons d ds)).1
  intro x
  rw [Key.left_key]
  simpa only [Nat.add_zero,Table.occurrence_count,reports] using
    first _ (InternalWork.queryBounds (ternary r.value) x) base 0 stored

def remaining {n} (r : Key.Radius) (Y : OccurrenceList (Vec n)) (xs : List (Vec n)) :=
  xs.dropWhile fun x => (reports r Y x).isEmpty

structure Fixed (w : Window) {n : ℕ} (r : Key.Radius) (base : ℕ) (m : Memory) : Prop where
  constants : Key.Constants m r
  dim : m 40 = n
  stride : m 41 = (2*n : ℕ)
  layer : m 59 = base
  high : 256 < base
  room : base+3^n ≤ w.hi

theorem Fixed.preserve {w n r base m z} (h : Fixed w (n := n) r base m) (f : SameOutside writes m z) :
    Fixed w (n := n) r base z :=
  ⟨h.constants.preserve f (by decide),(f 40 (by decide)).trans h.dim,(f 41 (by decide)).trans h.stride,
    (f 59 (by decide)).trans h.layer,h.high,h.room⟩

private theorem high_kept {m z : Memory} (f : SameOutside writes m z) {j : ℕ} (hj : 256 < j) :
    z j = m j := f j (by
  simp only [writes,Key.keyWrites,Key.writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    not_or,show ctl = 256 from rfl]; omega)

def LeftRows {n} (m : Memory) (p : ℕ) (xs : List (Vec n)) :=
  ∀ i : Fin xs.length, Key.Row m (p+2*n*i.val) xs[i.val]

private theorem tailRows {n m z p} {x : Vec n} {xs : List (Vec n)}
    (head : LeftRows m p (x::xs)) (keep : SameOutside writes m z) (high : 256 < p) :
    LeftRows z (p+2*n) xs := by
  intro i j
  have old := head i.succ j
  change Key.Cell m (p+2*n*(i.val+1)+2*j.val) (xs[i.val] j) at old
  have eqn : p+2*n+2*n*i.val+2*j.val = p+2*n*(i.val+1)+2*j.val := by ring
  rw [eqn]
  exact ⟨(high_kept keep (by omega)).trans old.num,(high_kept keep (by omega)).trans old.den⟩

/-- Register 67 only needs a value on a live report. An exhausted search can
leave the last previously compared key there. -/
structure Result {n} (r : Key.Radius) (Y : OccurrenceList (Vec n)) (xs : List (Vec n))
    (p : ℕ) (z : Memory) : Prop where
  ptr : z 55 = (p+2*n*(xs.length-(remaining r Y xs).length) : ℕ)
  count : z 56 = ((remaining r Y xs).length : ℕ)
  row : match remaining r Y xs with
    | [] => z 4 = 0 ∧ z 68 = 0
    | x::_ => z 4 = 1 ∧ z 67 = ((Key.OfRow true r x).code.val : ℕ) ∧ z 68 = ((reports r Y x).length : ℕ)

private def read : Ops := [Machine.mov 67 100,.add 111 59 100,.load 68 111]
private def found : Ops := [.const 4 1,.const 110 0]
private def advance : Ops := [.add 55 55 41,.sub 56 56 13,Machine.mov 110 56]
private def pass := Machine.chain [Machine.key 55 true,block read,.ifPos 68 (block found) (block advance)]

local macro "scan_block" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [read,found,advance,Machine.mov,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bank,
     Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
     writes,Key.writes,Key.keyWrites,show ctl = 256 from rfl,show bits (0:ℤ)=0 from rfl, *] <;>
    (repeat' apply And.intro) <;> first | assumption | rfl | omega | ((repeat' split) <;> first | assumption | omega) | skip)

private theorem read_count {w : Window} {m : Memory} {base key count : ℕ}
    (layer : m 59 = base) (keyReg : m 100 = key) (zero : m 12 = 0)
    (cell : m (base+key) = count) (hi : 256 < base) (room : base+key < w.hi) (bound : count ≤ w.hi) :
    let u := evalBlock read m
    Steps w (block read) m u 3 ∧ SameOutside ({67,68,111} : Finset ℕ) m u ∧
      u 67 = key ∧ u 68 = count := by
  have wb : addressBits base ≤ _ := Rank.address_word w (show base ≤ w.hi by omega)
  have wk : addressBits key ≤ _ := Rank.address_word w (show key ≤ w.hi by omega)
  have wc : addressBits count ≤ _ := Rank.address_word w bound
  have wa : bits ((base:ℤ)+key) ≤ (w.env 0).width := by simpa only [Nat.cast_add] using Rank.address_word w room.le
  have ad : ((base:ℤ)+key).toNat = base+key := by omega
  have safe : safeBlock w read m := by scan_block
  have wr : writesIn ({67,68,111} : Finset ℕ) read m := by scan_block
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  scan_block

private theorem advance_row {w : Window} {m : Memory} (p stride k : ℕ)
    (base : m 55 = p) (diff : m 41 = stride) (left : m 56 = (k+1 : ℕ))
    (one : m 13 = 1) (zero : m 12 = 0) (room : p+stride ≤ w.hi) (bound : k+1 ≤ w.hi)
    (high : 256 < w.hi) :
    let u := evalBlock advance m
    Steps w (block advance) m u 3 ∧ SameOutside ({55,56,110} : Finset ℕ) m u ∧
      u 55 = (p+stride : ℕ) ∧ u 56 = k ∧ u 110 = k := by
  have wp : addressBits p ≤ _ := Rank.address_word w (show p ≤ w.hi by omega)
  have ws : addressBits stride ≤ _ := Rank.address_word w (show stride ≤ w.hi by omega)
  have w₁ : bits ((k:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w bound
  have wk : addressBits k ≤ _ := Rank.address_word w (show k ≤ w.hi by omega)
  have wo := Rank.address_word w (show 1 ≤ w.hi by omega)
  have safe : safeBlock w advance m := by scan_block
  have wr : writesIn ({55,56,110} : Finset ℕ) advance m := by scan_block
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  scan_block

private theorem loop {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (B base : ℕ) (xs : List (Vec n)) (p : ℕ) (m : Memory) (fixed : Fixed w (n := n) r base m)
    (table : CountRow r Y m base) (rows : LeftRows m p xs) (ptr : m 55 = p)
    (len : m 56 = xs.length) (guard : m 110 = xs.length) (off : m 4 = 0)
    (last : xs = [] → m 68 = 0) (high : 256 < p) (room : p+2*n*xs.length ≤ w.hi)
    (bound : xs.length ≤ w.hi) (right : Y.length ≤ w.hi)
    (sz : ∀ x ∈ xs, ∀ i, Key.Size r (x i) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    ∃ u k, Steps w (.whilePos 110 pass) m u k ∧
      k ≤ (26*n+20)*(xs.length-(remaining r Y xs).length+1)+3 ∧
      SameOutside writes m u ∧ Result r Y xs p u := by
  have bankOK : ctl < w.hi := by have := fixed.high; have := fixed.room; change 256 < _; omega
  induction xs generalizing m p with
  | nil =>
    have exit := Steps.whileDone (r := (110 : Reg)) (body := pass) (m := m)
      (by change ¬0 < m 110; simpa using guard.le) bankOK (by simp [guard,show bits (0:ℤ)=0 from rfl])
    have keep : SameOutside writes m (m.update ctl 1) := (SameOutside.refl _ _).update (by decide) 1
    refine ⟨_,3,exit,by omega,keep,?_⟩
    constructor <;> simp [remaining,show ctl = 256 from rfl,Finsupp.update_apply,off,last rfl,ptr,len]
  | cons x xs ih =>
    have xp : Key.Row m p x := by simpa using rows 0
    have rr : p+2*n ≤ w.hi := by simp only [List.length_cons,Nat.mul_succ] at room; omega
    have kwh : 3^n ≤ w.hi := by have bon := fixed.room; omega
    obtain ⟨v,k,key,kc,kf,code⟩ := Key.steps true 55 r x p B fixed.constants xp ptr fixed.dim
      high rr kwh (sz x (by simp)) wide
    let K := (Key.OfRow true r x).code.val
    let C := (reports r Y x).length
    have root := fixed.high
    have within : base+K < w.hi := Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Key.OfRow true r x).code.isLt _) fixed.room
    have bounded : C ≤ w.hi := (InternalWork.queryIds_nodup Y _ x).length_le_card.trans
      (by simpa using right)
    have f₁ := kf.mono (show Key.keyWrites ⊆ writes from Finset.subset_union_left)
    have fixedV := fixed.preserve f₁
    have raw := (high_kept f₁ (show 256 < base+K by omega)).trans (table x)
    let t := evalBlock read v
    obtain ⟨readRun,readF,tk,tc⟩ := read_count fixedV.layer code fixedV.constants.zero raw root within bounded
    have f₂ := f₁.trans (readF.mono (show {67,68,111} ⊆ writes by decide))
    have fw : bits (t 68) ≤ _ := tc ▸ Rank.address_word w bounded
    have gw : bits (m 110) ≤ _ := guard ▸ Rank.address_word w bound
    have pos : 0 < m 110 := by rw [guard]; simp
    have tc' : t 68 = C := tc
    by_cases skipRow : C = 0
    · have pval := (readF 55 (by decide)).trans ((kf 55 (by decide)).trans ptr)
      have lval := (readF 56 (by decide)).trans ((kf 56 (by decide)).trans len)
      have fixT := fixed.preserve f₂
      obtain ⟨step,fr,ap,al,ag⟩ := advance_row p (2*n) xs.length pval fixT.stride lval
        fixT.constants.one fixT.constants.zero rr bound bankOK
      let a := evalBlock advance t
      have arm := Steps.ifFalse (r := (68 : Reg)) (a := block found) (m := t)
        (by change ¬0 < t 68; omega) bankOK fw step
      have body := key.seq (readRun.seq (arm.seq (Steps.skip w _)))
      let z := (a.update ctl 1).update ctl 1
      have keep : SameOutside writes m z :=
        ((f₂.trans (fr.mono (show {55,56,110} ⊆ writes by decide))).update (by decide) 1).update (by decide) 1
      have t4 := (readF 4 (by decide)).trans ((kf 4 (by decide)).trans off)
      have a4 := (fr 4 (by decide)).trans t4
      have a68 := (fr 68 (by decide)).trans tc'
      have clean : ∀ j < 256, z j = a j := by intro j hj; simp [z,Finsupp.update_apply,show ctl = 256 from rfl,ne_of_lt hj]
      have next := ih (p+2*n) z (fixed.preserve keep)
        (fun y => (high_kept keep (by have := fixed.high; omega)).trans (table y)) (tailRows rows keep high)
        ((clean 55 (by decide)).trans ap) ((clean 56 (by decide)).trans al) ((clean 110 (by decide)).trans ag)
        ((clean 4 (by decide)).trans a4) (fun _ => by rw [clean 68 (by decide),a68,skipRow]; rfl)
        (by omega) (by simp only [List.length_cons,Nat.mul_succ] at room; omega)
        (by simpa using (Nat.le_succ xs.length).trans bound) (fun y hy => sz y (by simp [hy]))
      obtain ⟨u,j,rest,jc,f,out⟩ := next
      have trace := Steps.whileMore (r := (110 : Reg)) (m := m) pos bankOK gw body rest
      have empty : (reports r Y x).isEmpty = true := List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp skipRow)
      have tail : remaining r Y (x::xs) = remaining r Y xs := by simp [remaining,empty]
      have shrink : (remaining r Y xs).length ≤ xs.length := List.length_dropWhile_le _ xs
      have diff : (x::xs).length-(remaining r Y xs).length = xs.length-(remaining r Y xs).length+1 := by simp; omega
      refine ⟨_,_,trace,?_,keep.trans f,?_⟩
      · rw [tail,diff,Nat.mul_succ]; omega
      · refine ⟨?_,by rw [tail]; exact out.count,by rw [tail]; exact out.row⟩
        rw [tail,diff,Nat.mul_succ]
        convert out.ptr using 1 <;> push_cast <;> ring
    · have foundSafe : safeBlock w found t := by
        have inside : 256 < w.hi := bankOK
        have one : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (show 1 ≤ w.hi by omega)
        simp [found,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,
          show bits (0:ℤ)=0 from rfl] <;> omega
      let a := evalBlock found t
      have ff : SameOutside ({4,110} : Finset ℕ) t a :=
        evalBlock_frame (ops := found) (by simp [writesIn,found,Named.Op.lower,bank,Op.writeAddress])
      have flags : a 4 = 1 ∧ a 110 = 0 := by simp [a,found,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
      have arm := Steps.ifTrue (r := (68 : Reg)) (b := block advance) (by change 0 < t 68; omega)
        bankOK fw (Steps.block _ foundSafe)
      have body := key.seq (readRun.seq (arm.seq (Steps.skip w _)))
      have low (j : ℕ) (hj : j < 256) : (a.update ctl 1) j = a j := by simp [Finsupp.update_apply,show ctl = 256 from rfl,ne_of_lt hj]
      have zc := (low 110 (by decide)).trans flags.2
      have exit := Steps.whileDone (r := (110 : Reg)) (body := pass) (m := a.update ctl 1)
        (by change ¬0 < (a.update ctl 1) 110; omega) bankOK (by change bits ((a.update ctl 1) 110) ≤ _; rw [zc]; exact Nat.zero_le _)
      have trace := Steps.whileMore (r := (110 : Reg)) (m := m) pos bankOK gw body exit
      have f : SameOutside writes m ((a.update ctl 1).update ctl 1) :=
        ((f₂.trans (ff.mono (show {4,110} ⊆ writes by decide))).update (by decide) 1).update (by decide) 1
      have nonempty : (reports r Y x).isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
        intro e; apply skipRow; simp [C,e])
      have same : remaining r Y (x::xs) = x::xs := by simp [remaining,nonempty]
      have touched (j : ℕ) (hj : j < 256) : ((a.update ctl 1).update ctl 1) j = a j :=
        by simp [Finsupp.update_apply,show ctl = 256 from rfl,ne_of_lt hj]
      refine ⟨_,_,trace,by rw [same]; simp [found]; omega,f,?_⟩
      constructor <;> rw [same] <;> simp (config := {failIfUnchanged := false}) only [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      · exact (touched _ (by decide)).trans ((ff _ (by decide)).trans ((readF _ (by decide)).trans ((kf _ (by decide)).trans ptr)))
      · exact (touched _ (by decide)).trans ((ff _ (by decide)).trans ((readF _ (by decide)).trans ((kf _ (by decide)).trans len)))
      · exact ⟨(touched _ (by decide)).trans flags.1,(touched _ (by decide)).trans ((ff _ (by decide)).trans tk),
          (touched _ (by decide)).trans ((ff _ (by decide)).trans tc)⟩

/-- Exact register state at the next guard or at normal exhaustion. The cost
grows with the number of inspected left rows, independently of earlier ranks. -/
theorem steps {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (B base : ℕ) (xs : List (Vec n)) (p : ℕ) (m : Memory) (fixed : Fixed w (n := n) r base m)
    (table : CountRow r Y m base) (rows : LeftRows m p xs) (ptr : m 55 = p)
    (len : m 56 = xs.length) (high : 256 < p) (room : p+2*n*xs.length ≤ w.hi)
    (bound : xs.length ≤ w.hi) (right : Y.length ≤ w.hi)
    (sz : ∀ x ∈ xs, ∀ i, Key.Size r (x i) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    ∃ z k, Steps w Machine.seek m z k ∧
      k ≤ (26*n+20)*(xs.length-(remaining r Y xs).length+1)+7 ∧
      SameOutside (insert 69 writes) m z ∧ z 69 = 0 ∧ Result r Y xs p z := by
  let ops : Ops := [.const 69 0,.const 68 0,.const 4 0,Machine.mov 110 56]
  let v := evalBlock ops m
  let d : Finset ℕ := {69,68,4,110}
  have zero := fixed.constants.zero
  have width : addressBits xs.length ≤ _ := Rank.address_word w bound
  have bankOK : 256 < w.hi := by omega
  have safe : safeBlock w ops m := by dsimp [ops]; scan_block
  have fr : SameOutside d m v := evalBlock_frame (ops := ops)
    (by simp [ops,d,Machine.mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have regs : v 69 = 0 ∧ v 68 = 0 ∧ v 4 = 0 ∧ v 110 = xs.length := by dsimp [v,ops]; scan_block
  have fixV : Fixed w (n := n) r base v := ⟨fixed.constants.preserve fr (by decide),
    (fr 40 (by decide)).trans fixed.dim,(fr 41 (by decide)).trans fixed.stride,
    (fr 59 (by decide)).trans fixed.layer,fixed.high,fixed.room⟩
  have upper {i : ℕ} (hi : 256 < i) := fr i (by simp [d]; omega)
  obtain ⟨u,k,run,cost,frame,out⟩ := loop r Y B base xs p v fixV
    (fun x => (upper (by have := fixed.high; omega)).trans (table x))
    (fun i j => ⟨(upper (by omega)).trans (rows i j).num,(upper (by omega)).trans (rows i j).den⟩)
    ((fr 55 (by decide)).trans ptr) ((fr 56 (by decide)).trans len) regs.2.2.2 regs.2.2.1
    (fun _ => regs.2.1) high room bound right sz wide
  exact ⟨_,_,(Steps.block _ safe).seq (run.seq (Steps.skip w _)),by change 4+(k+0) ≤ _; omega,
    (fr.mono (show d ⊆ insert 69 writes by decide)).trans (frame.mono (Finset.subset_insert ..)),
    (frame 69 (by decide)).trans regs.1,out⟩

end LinftySVP.Layered.Main.Impl.Merge.Seek
