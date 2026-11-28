import LinftySVP.Layered.Impl.Parameters.EndpointValues
import LinftySVP.Layered.Impl.Parameters.InverseMatrix

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Structured Model Kit ReduceBasis Preprocess.Radius

def sampleWrites : Finset ℕ := {5} ∪ Finset.Icc 36 51 ∪ {ctl}
def startPtr (a : Input) (w : Window) (inverse : Bool) := if inverse then InverseInput.output w a.n else w.ptr+2
def stride (n : ℕ) (inverse : Bool) := if inverse then 2*n else 2
def linePtr (a : Input) (w : Window) (b : Bool) (i : ℕ) := startPtr a w b+i*stride a.n b

structure Source (a : Input) (w : Window) (m : Memory) : Prop where
  basis : Prime.Prepare.readWordsAt m (w.ptr+1) (wordsB a.B)
  inverse : ∀ i j : Fin a.n,
    Rational.Pair m (InverseInput.output w a.n+2*(i.val*a.n+j.val)) (rationalInverse a.B i j)

theorem Source.keep {a w m u} (s : Source a w m) {writes : Finset ℕ}
    (fr : SameOutside writes m u) (bank : writes ⊆ Finset.range 258) : Source a w u := by
  have lo := w.above
  refine ⟨s.basis.keep fr (by omega) bank,fun i j => ?_⟩
  let p := InverseInput.output w a.n+2*(i.val*a.n+j.val)
  have high : 257 < p := by unfold p InverseInput.output InverseInput.spill; omega
  have eq (q : ℕ) (hi : 257 < q) := fr q (fun h => by have := Finset.mem_range.mp (bank h); omega)
  exact ⟨(eq p high).trans (s.inverse i j).num,(eq (p+1) (by omega)).trans (s.inverse i j).den⟩

private theorem row_layout {a w m} (s : Source a w m) (i : Fin a.n) :
    MatrixAt m (linePtr a w true i.val) 2 (row a i) := by
  intro j hj
  let jj : Fin a.n := ⟨j,(by simpa [row] using hj)⟩
  have list : (row a i)[j] = [rationalInverse a.B i jj] := List.getElem_ofFn _
  rw [list]
  intro k hk
  have k0 : k=0 := by simp at hk; omega
  subst k
  have addr : linePtr a w true i.val+2*j+0*2 = InverseInput.output w a.n+2*(i.val*a.n+j) := by
    simp [linePtr,startPtr,stride]; ring
  rw [addr]
  exact ⟨(s.inverse i jj).num,(s.inverse i jj).den⟩

private theorem col_layout {a w m} (s : Source a w m) (i : Fin a.n) :
    ColAt m (linePtr a w false i.val) (2*a.n) (col a i) := by
  have bound : i.val < (columns a.B).length := by simp [columns]
  have h := (matrix_read (A := a.B) (ptr := w.ptr+1) s.basis) i.val bound
  have e : (columns a.B)[i.val] = col a i := (List.getElem_ofFn (f := fun j => col a j) (by simp))
  rw [e] at h
  simpa only [linePtr,startPtr,stride,Bool.false_eq_true,ite_false,Nat.mul_comm i.val 2] using h

structure Constants (n p : ℕ) (m : Memory) : Prop where
  dimension : m 221 = n
  ptr : m 222 = p
  one : m 9 = 1
  zero : m 10 = 0
  two : m 12 = 2

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "sample_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    rowStart,columnStart,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem row_start {w : Window} {m : Memory} {n p : ℕ} (c : Constants n p m)
    (hi : p+2*n+2 ≤ w.hi) (lo : 257 < p) :
    let u := evalBlock rowStart m
    Steps w (block rowStart) m u 6 ∧ SameOutside ({36,37,5,43,38,39} : Finset ℕ) m u ∧
      MatrixCursor u p 1 n ∧ Fraction.zero.atRegs u 38 := by
  obtain ⟨dim,ptr,one,zero,two⟩ := c
  have wn := addressWidth (w := w) (x := n) (by omega)
  have wp := addressWidth (w := w) (x := p) (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (by omega : 1 ≤ w.hi)
  have w2 : bits 2 ≤ (w.env 0).width := addressWidth (by omega : 2 ≤ w.hi)
  have wz : bits 0 = 0 := rfl
  refine ⟨Steps.block rowStart (by sample_eval),evalBlock_frame (ops := rowStart) (by sample_eval),⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩ <;> sample_eval

private def rowResult : Ops := [.add 46 38 10,.add 47 39 10]
private def colResult : Ops := [.add 46 45 10,.add 47 44 10]

private theorem row_result {w : Window} {m : Memory} (p : Fraction) (rep : p.atRegs m 38)
    (zero : m 10 = 0) {B : ℕ} (width : p.width B) (fit : B ≤ (w.env 0).width) (room : 256 < w.hi) :
    let u := evalBlock rowResult m
    Steps w (block rowResult) m u 2 ∧ SameOutside ({46,47} : Finset ℕ) m u ∧ p.atRegs u 46 := by
  obtain ⟨n,d⟩ := rep
  change m 39 = (p.den : ℤ) at d
  have wn := width.1.trans fit; have wd := width.2.trans fit
  have w0 : bits 0 = 0 := rfl
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := rowResult) ?_,⟨?_,?_⟩⟩ <;> unfold rowResult <;> sample_eval

private theorem column_start {w : Window} {m : Memory} {n p : ℕ} (c : Constants n p m)
    (hi : n ≤ w.hi) (top : p ≤ w.hi) (lo : 257 < p) :
    let u := evalBlock columnStart m
    Steps w (block columnStart) m u 5 ∧ SameOutside ({41,42,43,44,45} : Finset ℕ) m u ∧
      Position u p (2*n) n ∧ Fraction.zero.atRegs u 44 := by
  obtain ⟨dim,ptr,one,zero,two⟩ := c
  have wn := addressWidth (w := w) hi
  have wp := addressWidth (w := w) top
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (by omega : 1 ≤ w.hi)
  have w0 : bits 0 = 0 := rfl
  refine ⟨Steps.block columnStart (by sample_eval),evalBlock_frame (ops := columnStart) (by sample_eval),
    ⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩ <;> sample_eval

private theorem col_result {w : Window} {m : Memory} (p : Fraction) (pos : 0 < p.value) (rep : p.atRegs m 44)
    (zero : m 10 = 0) {B : ℕ} (width : p.width B) (fit : B ≤ (w.env 0).width) (room : 256 < w.hi) :
    let u := evalBlock colResult m
    Steps w (block colResult) m u 2 ∧ SameOutside ({46,47} : Finset ℕ) m u ∧ (reciprocal p pos).atRegs u 46 := by
  obtain ⟨n,d⟩ := rep
  change m 45 = (p.den : ℤ) at d
  have wn := width.1.trans fit; have wd := width.2.trans fit
  have w0 : bits 0 = 0 := rfl
  have eq : (p.num.toNat : ℤ) = p.num := Int.toNat_of_nonneg (reciprocal_num_pos p pos).le
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := colResult) ?_,⟨?_,?_⟩⟩
  all_goals first | change _ = (p.num.toNat : ℤ); rw [eq] | skip
  all_goals unfold colResult; sample_eval

def space (a : Input) (w : Window) := InverseInput.output w a.n+2*(a.n*a.n)+2*a.n+4 ≤ w.hi

theorem root_space (a : Input) : space a (rootWindow a) := by
  have h := packet_capacity a.n a.S
  unfold packetPadding at h
  change 258+2+2*(a.n*a.n)+6+3*(a.n*a.n)+2*(a.n*a.n)+2*a.n+4 ≤ cap a.n a.S
  unfold cap
  rw [Nat.add_mul]; omega

theorem line_room (a : Input) {w : Window} (fits : space a w) (i : Fin a.n) :
    linePtr a w true i.val+2*a.n+2 ≤ w.hi ∧
    linePtr a w false i.val+a.n*(2*a.n) ≤ w.hi := by
  have product := Nat.mul_le_mul_right a.n (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.succ_mul] at product
  unfold linePtr startPtr stride space InverseInput.output InverseInput.spill at *
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rw [show i.val*(2*a.n) = 2*(i.val*a.n) by ring,
    show a.n*(2*a.n) = 2*(a.n*a.n) by ring]
  omega

theorem sample_path (a : Input) {w : Window} (b : Bool) (i : Fin a.n) {m : Memory}
    (src : Source a w m) (c : Constants a.n (linePtr a w b i.val) m) (fits : space a w) (fit : stdWidth a ≤ w.width) :
    ∃ u k, Steps w (sample b) m u k ∧ k ≤ 36*a.n+12 ∧ SameOutside sampleWrites m u ∧
      (sampleValue a b i).atRegs u 46 ∧ (sampleValue a b i).width (lineWidth a) := by
  have lo := w.above
  have rooms := line_room a fits i
  have wf := width_fit a fit
  have eb := entry_le a
  have b1 : 1 ≤ entryWidth a := by unfold entryWidth; omega
  cases b with
  | true =>
    let p := linePtr a w true i.val
    have low : 257 < p := by simp [p,linePtr,startPtr,InverseInput.output,InverseInput.spill]; omega
    obtain ⟨start,f0,regs,acc⟩ := row_start c rooms.1 low
    let s := evalBlock rowStart m
    have data := row_layout (src.keep f0 (by decide)) i
    have sizes (qs : List ℚ) (h : qs ∈ row a i) : qs.length = 1 := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; rfl
    have words (qs : List ℚ) (h : qs ∈ row a i) (q : ℚ) (hq : q ∈ qs) :=
      (fun j hj => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
        obtain rfl := List.mem_singleton.mp hq
        exact inverseWords a i k j hj : ∀ z ∈ wordsQ q, bits z ≤ entryWidth a)
    have len : (row a i).length = a.n := List.length_ofFn
    obtain ⟨t,k,ran,kb,tf,rep,bound⟩ := matrix_scan (w := w) (n := 1) (B := entryWidth a) (by decide) b1
      (row a i) sizes words (by simpa only [len] using regs) data low
      (by rw [len]; omega) (by omega) 0 Fraction.zero acc ⟨Nat.zero_le _,by simp; decide⟩
      (by rw [Nat.zero_add,len]; change lineWidth a ≤ _; omega)
    rw [len] at kb bound; rw [Nat.zero_add] at bound
    obtain ⟨endRun,ef,out⟩ := row_result (w := w) _ rep ((tf 10 (by decide)).trans regs.zero) bound
      (by change lineWidth a ≤ _; omega) (by omega)
    exact ⟨_,_,start.seq (ran.seq endRun),by omega,
      ((f0.mono (by decide : _ ⊆ sampleWrites)).trans (tf.mono (by decide))).trans (ef.mono (by decide)),
      out,bound⟩
  | false =>
    let p := linePtr a w false i.val
    have low : 257 < p := by simp [p,linePtr,startPtr]; omega
    have n2 := Nat.le_mul_self a.n
    have top := rooms.2
    have dn : a.n ≤ w.hi := by unfold space InverseInput.output at fits; omega
    obtain ⟨start,f0,reg,acc⟩ := column_start c dn (by omega : p ≤ w.hi) low
    have data := col_layout (src.keep f0 (by decide)) i
    have words (q : ℚ) (hq : q ∈ col a i) : ∀ z ∈ wordsQ q, bits z ≤ entryWidth a := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq; exact inputWords a j i
    have len : (col a i).length = a.n := List.length_ofFn
    obtain ⟨t,k,ran,kb,tf,rep⟩ := column_scan (w := w) (p := p) (stride := 2*a.n) (B := entryWidth a) (by omega) (col a i) words
      (by simpa only [len] using reg) data low (by have := a.valid.1; omega) (by rwa [len])
      Fraction.zero acc ⟨Nat.zero_le _,b1⟩
    rw [len] at kb
    have bw := column_width b1 words
    obtain ⟨endRun,ef,out⟩ := col_result (w := w) _ (col_pos a i) rep ((tf 10 (by decide)).trans reg.zero) bw
      (by omega) (by omega)
    have bound := reciprocal_width (col_pos a i) bw
    exact ⟨_,_,start.seq (ran.seq endRun),by omega,
      ((f0.mono (by decide : _ ⊆ sampleWrites)).trans (tf.mono (by decide))).trans (ef.mono (by decide)),
      out,⟨bound.1.trans eb,bound.2.trans eb⟩⟩

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
