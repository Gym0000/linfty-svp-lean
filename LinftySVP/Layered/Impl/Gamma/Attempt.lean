import LinftySVP.Layered.Impl.Gamma.Depth
import LinftySVP.Layered.Impl.Gamma.Formula
import LinftySVP.Layered.Impl.Gamma.Root

/-! The exact frozen rejection budget, computed from the dimension and
public bit length in the registers loaded by the Gamma entry code. -/

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LinftySVP.Layered.Main.Impl.Gamma.Attempt
open Algorithm Structured Model Kit Formula
open Implementation

private def lit := Expr.const
private def arg := Expr.read
private def plus := Expr.bin .add
private def times := Expr.bin .mul
private def pow := Expr.bin .pow
private def n := arg .dim
private def S := arg .inputLength
private def H := arg .height
private def three := lit 3
private def two := lit 2
private def one := lit 1
private def eQ := pow two (plus (arg .depth) two)
private def eHeight := times eQ (pow (plus n two) (lit 10))
private def eIntensity := times (pow two (times three H)) (arg .root)
private def ePrice := times (lit (10^60)) (pow (plus (plus n S) one) (lit 128))
private def eWork := times (times (pow three n) (pow two (times (lit 8) H))) ePrice
private def eScales := times (lit 10000) (pow (plus S one) (lit 7))
private def eCalls := times (times eScales (plus eQ one))
  (plus (plus eWork (times (times three eIntensity) (plus n one))) (plus n one))

private def values (dim size height : ℕ) : Values
  | .dim => dim
  | .inputLength => size
  | .depth => computedDepth dim
  | .root => k dim
  | .height => height

private theorem call_expression (dim size : ℕ) :
    eCalls.value (values dim size (h dim)) = ClosureThreshold.calls dim size := by
  unfold ClosureThreshold.calls
  rw [ClosureThreshold.Wmax_eq]
  change _ * (2^(computedDepth dim+2)+1) *
    (3^dim*2^(8*h dim)*(10^60*(dim+size+1)^128)+3*(2^(3*h dim)*k dim)*(dim+1)+(dim+1)) = _
  unfold ClosureThreshold.scaleAllowance Q N
  rw [show eScales.value (values dim size (h dim)) = 10000*(size+1)^7 from rfl]
  simp only [Nat.add_assoc]

private theorem height_valid (dim size ht : ℕ) : eHeight.valid (values dim size ht) := by
  simp [eHeight,eQ,pow,times,plus,n,arg,two,lit,values,Expr.valid,Expr.value,
    Operation.valid,Operation.eval]

private theorem calls_valid (dim size : ℕ) (hn : 0 < dim) (hs : 0 < size) :
    eCalls.valid (values dim size (h dim)) := by
  have hh := h_ge_two dim
  have hp : 0 < h dim := by omega
  have hk := k_pos dim
  simp [eCalls,eScales,eQ,eWork,ePrice,eIntensity,pow,times,plus,n,S,H,
    arg,one,two,three,lit,values,Expr.valid,Expr.value,Operation.valid,Operation.eval,hp,hn,hk]
  repeat' apply And.intro
  all_goals first | positivity | omega

private def logInit : Ops := [.sub 70 150 9,.const 72 0,.const 73 2]
private def logCode : Text := .seq (block logInit) Range.bitCount
private def logWrites : Finset ℕ := {70,72,73,ctl}
private def heightCode : Text := .seq (eHeight.text 150) (.seq logCode (block (move 67 72)))
private def finish : Ops := [.add 68 72 5,.const 66 20,.add 68 68 66]
private def budgetCode : Text := .seq (eCalls.text 150) (.seq logCode (block finish))
private def clearHeight : Ops := [.const 67 0]

def code : Text :=
  .seq (block clearHeight) (.seq Depth.code (.seq Root.code (.seq heightCode budgetCode)))

def writes : Finset ℕ := Finset.Icc 66 256

local macro "budget_eval" : tactic => `(tactic|
  simp [Scalar.checked,writesIn,evalBlock,Named.Op.lower,bank,Op.instruction,Op.writeAddress,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,show ctl = 256 from rfl, *] <;> omega)

private theorem log_run {w : Window} {b x : ℕ} {m : Memory}
    (room : 256 < w.hi) (fit : b ≤ (w.env 0).width) (bTwo : 2 ≤ b)
    (pos : 0 < x) (one : m 9 = 1) (argument : m 150 = x) (xWidth : addressBits x ≤ b) :
    ∃ u, Charge.Steps w b logCode m u (5*Nat.clog 2 x+6) ∧
      SameOutside logWrites m u ∧ u 72 = Nat.clog 2 x := by
  have zw : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have ow : bits (1 : ℤ) ≤ b := by change 1 ≤ b; omega
  have tw : bits (2 : ℤ) ≤ b := bTwo
  have bound : addressBits (x-1) ≤ b := (Nat.size_le_size (Nat.sub_le x 1)).trans xWidth
  have total : addressBits (0+(x-1).size) ≤ b := by
    rw [Nat.zero_add]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans bound
  have safe : Scalar.checked w.hi b logInit m := by unfold logInit; budget_eval
  have owns : writesIn logWrites logInit m := by unfold logInit logWrites; budget_eval
  let t := evalBlock logInit m
  have ba (i : Fin 256) : Main.bank.address 0 i = i.val := Nat.zero_add _
  have t70 : t 70 = ((x-1 : ℕ) : ℤ) := by
    simpa [t,logInit,evalBlock,Named.Op.lower,ba,Op.eval,Finsupp.update_apply,argument,one]
      using (by omega)
  have t72 : t 72 = 0 := by
    simp [t,logInit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have t73 : t 73 = 2 := by
    simp [t,logInit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have keep := evalBlock_frame owns
  obtain ⟨u,path,frame,_,out⟩ := Scalar.bitCount (x-1) 0 t70 t72
    ((keep 9 (by decide)).trans one) t73 room bTwo fit bound total
  refine ⟨u,?_,keep.trans (frame.mono (by decide)),?_⟩
  · rw [Range.clog_eq_size pos,show 5*(x-1).size+6 = logInit.length+(5*(x-1).size+3) by
      simp [logInit]; omega]
    exact (safe.block fit).seq path
  · simpa only [Nat.zero_add,Range.clog_eq_size pos] using out

private theorem height_run {w : Window} {dim size b : ℕ} {m : Memory}
    (room : 256 < w.hi) (fit : b ≤ (w.env 0).width) (bTwo : 2 ≤ b)
    (entry : Entry (values dim size 0) m) (word : addressBits (Q dim*(dim+2)^10) ≤ b) :
    ∃ u k, Charge.Steps w b heightCode m u k ∧ k ≤ 5*computedDepth dim+5*h dim+100 ∧
      SameOutside (stack 150 ∪ (logWrites ∪ {67})) m u ∧
      Entry (values dim size (h dim)) u := by
  let x := Q dim*(dim+2)^10
  have pos : 0 < x := Nat.mul_pos (Q_pos _) (by positivity)
  obtain ⟨v,first,f1,hv⟩ := Expr.run eHeight room fit (by omega)
    (height_valid dim size 0) word (r := 150) (by decide) (by decide) entry
  have eV := entry.keep f1 (by decide)
  obtain ⟨t,log,f2,out⟩ := log_run room fit bTwo pos eV.one hv word
  have hz : t 10 = 0 := (f2 _ (by decide)).trans eV.zero
  have hw : addressBits (h dim) ≤ b := by
    have le : h dim ≤ addressBits x := Nat.clog_le_of_le_pow (Nat.lt_size_self x).le
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (le.trans word)
  have ow : t 72 = (h dim : ℤ) := out
  have hword : addressBits (Nat.clog 2 x) ≤ b := hw
  have zw : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have safe : Scalar.checked w.hi b (move 67 72) t := by unfold move; budget_eval
  have touch : writesIn {67} (move 67 72) t := by unfold move; budget_eval
  let u := evalBlock (move 67 72) t
  have f3 := evalBlock_frame touch
  have keep := (f1.mono Finset.subset_union_left).trans
    ((f2.mono (Finset.subset_union_left.trans Finset.subset_union_right)).trans
      (f3.mono (Finset.subset_union_right.trans Finset.subset_union_right)))
  have h67 : u 67 = h dim := by
    simp [u,move,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hz,ow]
  refine ⟨u,_,first.seq (log.seq (safe.block fit)),?_,keep,?_⟩
  · change eHeight.fee (values dim size 0)+(5*h dim+6+(move 67 72).length) ≤ _
    simp [eHeight,eQ,pow,times,plus,n,arg,two,lit,values,Expr.fee,Expr.value,
      Operation.fee,Operation.eval,move]
    omega
  · refine ⟨fun field => ?_,(keep 9 (by decide)).trans entry.one,(keep 10 (by decide)).trans entry.zero⟩
    cases field
    all_goals first | exact h67 | exact (keep _ (by decide)).trans (entry.field _)

private theorem budget_run {w : Window} {dim size b : ℕ} {m : Memory}
    (hn : 0 < dim) (hs : 0 < size) (room : 256 < w.hi) (fit : b ≤ (w.env 0).width)
    (needed : ClosureThreshold.width dim size + 10 ≤ b)
    (entry : Entry (values dim size (h dim)) m) :
    ∃ u k, Charge.Steps w b budgetCode m u k ∧
      k ≤ 5*computedDepth dim+10*dim+55*h dim+5*Nat.clog 2 (ClosureThreshold.calls dim size)+850 ∧
      SameOutside (stack 150 ∪ (logWrites ∪ {66,68})) m u ∧
      u 68 = attempts dim size := by
  let x := ClosureThreshold.calls dim size
  have bounds := ClosureThreshold.widths dim size
  have word : addressBits x ≤ b := bounds.callCap.trans (by omega)
  have tw : 2 ≤ b := by omega
  have srcWord : addressBits (eCalls.value (values dim size (h dim))) ≤ b := by
    rw [call_expression]
    exact word
  obtain ⟨v,first,f1,hv⟩ := Expr.run eCalls room fit (by omega)
    (calls_valid dim size hn hs) srcWord (r := 150) (by decide) (by decide) entry
  rw [call_expression] at hv
  have eV := entry.keep f1 (by decide)
  obtain ⟨t,log,f2,out⟩ := log_run room fit tw (ClosureThreshold.calls_pos dim size) eV.one hv word
  have td : t 5 = dim := (f2 5 (by decide)).trans (eV.field .dim)
  have dimWin : addressBits dim ≤ b := bounds.dimension.trans (by omega)
  have hLog := bounds.callLogValue
  have clogWord : addressBits (Nat.clog 2 x) ≤ b :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hLog.trans (by omega))
  have cw : addressBits (Nat.clog 2 (ClosureThreshold.calls dim size)) ≤ b := clogWord
  have hSum : bits ((Nat.clog 2 (ClosureThreshold.calls dim size) : ℤ)+dim) ≤ b := by
    rw [← Int.natCast_add]
    apply (Nat.size_le_size ?_).trans (bounds.attemptCap.trans (by omega))
    rw [ClosureThreshold.attempts_eq]
    omega
  have w20 : bits (20 : ℤ) ≤ b := by change 5 ≤ b; omega
  have safe : Scalar.checked w.hi b finish t := by unfold finish; budget_eval
  have touch : writesIn {66,68} finish t := by unfold finish; budget_eval
  have out' : evalBlock finish t 68 = attempts dim size := by
    change evalBlock finish t 68 = (ClosureThreshold.attempts dim size : ℤ)
    rw [ClosureThreshold.attempts_eq]
    unfold finish
    budget_eval
  refine ⟨_,_,first.seq (log.seq (safe.block fit)),?_,?_,out'⟩
  · simp [eCalls,eScales,eQ,eWork,ePrice,eIntensity,pow,times,plus,n,S,H,arg,one,two,three,lit,
      values,Expr.fee,Expr.value,Operation.fee,Operation.eval,finish]
    omega
  · exact (f1.mono Finset.subset_union_left).trans
      ((f2.mono (Finset.subset_union_left.trans Finset.subset_union_right)).trans
        ((evalBlock_frame touch).mono (Finset.subset_union_right.trans Finset.subset_union_right)))

theorem run {w : Window} {dim size b : ℕ} {m : Memory}
    (hn : 0 < dim) (hs : 0 < size) (room : 256 < w.hi) (fit : b ≤ (w.env 0).width)
    (needDepth : Depth.needed dim ≤ b) (needRoot : 8*dim+20 ≤ b)
    (needed : ClosureThreshold.width dim size+10 ≤ b)
    (dm : m 5 = dim) (sm : m 69 = size) (oneR : m 9 = 1) (zeroR : m 10 = 0) :
    ∃ u j, Charge.Steps w b code m u j ∧ j ≤ 100*(b+20) ∧
      SameOutside writes m u ∧ u 68 = attempts dim size := by
  have zeroWord : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have safe : Scalar.checked w.hi b clearHeight m := by unfold clearHeight; budget_eval
  have touch : writesIn {67} clearHeight m := by unfold clearHeight; budget_eval
  let z := evalBlock clearHeight m
  have f := evalBlock_frame touch
  have z67 : z 67 = 0 := by unfold z clearHeight; budget_eval
  obtain ⟨t,depth,f1,dt⟩ := Depth.run hn ((f 5 (by decide)).trans dm)
    ((f 9 (by decide)).trans oneR) room needDepth fit
  obtain ⟨r,k,root,rootBound,f2,rt⟩ := Root.run room needRoot fit
    ((f1 5 (by decide)).trans ((f 5 (by decide)).trans dm))
    ((f1 9 (by decide)).trans ((f 9 (by decide)).trans oneR))
    ((f1 10 (by decide)).trans ((f 10 (by decide)).trans zeroR))
  have keep := (f.mono (by decide : ({67} : Finset ℕ) ⊆ writes)).trans
    ((f1.mono (by decide : Depth.writes ⊆ writes)).trans
      (f2.mono (by decide : Root.writes ⊆ writes)))
  have inHeight : Entry (values dim size 0) r := by
    refine ⟨fun field => ?_, (keep 9 (by decide)).trans oneR,(keep 10 (by decide)).trans zeroR⟩
    cases field
    · exact (keep 5 (by decide)).trans dm
    · exact (f2 69 (by decide)).trans ((f1 69 (by decide)).trans ((f 69 (by decide)).trans sm))
    · exact (f2 92 (by decide)).trans dt
    · exact rt
    · exact (f2 67 (by decide)).trans ((f1 67 (by decide)).trans z67)
  have bounds := ClosureThreshold.widths dim size
  have word : addressBits (Q dim*(dim+2)^10) ≤ b := by
    have h := (Nat.size_le_size (parameter_le_two_pow_h dim))
    rw [Nat.size_pow] at h
    exact h.trans (by have := bounds.heightValue; omega)
  obtain ⟨t,j,height,heightBound,f3,entry⟩ := height_run room fit (by omega) inHeight word
  obtain ⟨last,k',budget,budgetBound,f4,out⟩ := budget_run hn hs room fit needed entry
  refine ⟨last,_,(safe.block fit).seq (depth.seq (root.seq (height.seq budget))),?_,?_,out⟩
  · have bd := bounds.depthValue
    have bh := bounds.heightValue
    have bc := bounds.callLogValue
    have dimCap : dim ≤ b := by omega
    simp [clearHeight]
    omega
  · exact keep.trans ((f3.mono (by decide)).trans (f4.mono (by decide)))

end LinftySVP.Layered.Main.Impl.Gamma.Attempt
