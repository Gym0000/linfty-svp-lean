import LinftySVP.Layered.Impl.Gamma.Scalar
import LinftySVP.Implementation.ClosureThresholdRootMath

/-! Exact square-root threshold k(n), with a charged binary search. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Root
open Algorithm Structured Kit
open Implementation.ClosureThresholdRoot (Bracket bracket_start bisect bracket_finish)

def initPower (base : ℕ) : Ops := [.const 100 base,.add 101 5 10]
def prepareRoot : Ops := [.add 120 102 10,.const 100 9,.add 101 5 10]
def initSearch : Ops :=
  [.add 121 102 10,.const 122 2,.const 123 0,.add 124 5 5,.mul 126 120 120]

def inspect : Ops := [.add 125 123 126,.ediv 125 125 122,.mul 127 125 125,
  .mul 127 127 120,.sub 127 121 127]
def choose : Text := .ifPos 127 (block [.add 123 125 10]) (block [.add 126 125 10])
def decrement : Ops := [.sub 124 124 9]
def body : Text := .seq (block inspect) (.seq choose (block decrement))
def search : Text := .whilePos 124 body
def code : Text := .seq (.seq (block (initPower 2)) (Scalar.power 100 101 102))
  (.seq (.seq (block prepareRoot) (Scalar.power 100 101 102)) (.seq (block initSearch) search))
def writes : Finset ℕ := Finset.Icc 100 102 ∪ (Finset.Icc 120 127 ∪ {ctl})

private theorem sizeFromExp {v e : ℕ} (h : v ≤ 2^e) : addressBits v ≤ e+1 := by
  exact (Nat.size_le_size h).trans_eq (Nat.size_pow (n := e))

private theorem pow9 (n : ℕ) : 9^n ≤ 2^(4*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private structure Cursor (n j lo hi : ℕ) (m : Memory) : Prop where
  twoPow : m 120 = ((2^n : ℕ) : ℤ)
  ninePow : m 121 = ((9^n : ℕ) : ℤ)
  two : m 122 = 2
  low : m 123 = lo
  rest : m 124 = j
  high : m 126 = hi
  one : m 9 = 1
  zero : m 10 = 0
  bracket : Bracket n (2^j) lo hi

local macro "root_eval" : tactic => `(tactic|
  simp [Scalar.checked,writesIn,evalBlock,Named.Op.lower,bank,Op.instruction,Op.writeAddress,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,writes,show ctl = 256 from rfl, *] <;> omega)

private theorem inspection {w : Window} {m : Memory} {b n j lo hi : ℕ}
    (cur : Cursor n j lo hi m) (hroom : 256 < w.hi) (hb : 8*n+20 ≤ b) (fit : b ≤ (w.env 0).width) :
    let u := evalBlock inspect m
    let mid := (lo+hi)/2
    let gap := (9^n : ℤ) - ((2^n*(mid*mid) : ℕ) : ℤ)
    Charge.Steps w b (block inspect) m u 5 ∧ SameOutside {125,127} m u ∧
      u 125 = mid ∧ u 127 = gap ∧ bits gap ≤ b ∧ addressBits mid ≤ b := by
  let mid := (lo+hi)/2
  have low := cur.bracket.1
  have bh := cur.bracket.2.1
  have middle : mid ≤ hi := by dsimp [mid]; omega
  have mBound := middle.trans bh
  have pSum : lo+hi ≤ 2^(2*n+1) := by rw [pow_succ]; omega
  have pSq : mid*mid ≤ 2^(4*n) := by
    have prod := Nat.mul_le_mul mBound mBound
    rwa [← pow_add,show 2*n+2*n = 4*n by omega] at prod
  have pProd : mid*mid*2^n ≤ 2^(5*n) := by
    have h := Nat.mul_le_mul_right (2^n) pSq
    rwa [← pow_add,show 4*n+n = 5*n by omega] at h
  have word {v e : ℕ} (hv : v ≤ 2^e) (he : e+2 ≤ b) : addressBits v ≤ b-1 := by
    have := sizeFromExp hv
    omega
  have wl := word (show lo ≤ 2^(2*n) by omega) (by omega)
  have wh := word bh (by omega)
  have ws : bits ((lo : ℤ)+hi) ≤ b := by
    rw [← Int.natCast_add]
    exact (word pSum (by omega)).trans (Nat.sub_le ..)
  have wMid : addressBits mid ≤ b := (word mBound (by omega)).trans (Nat.sub_le ..)
  have wSq : bits ((mid : ℤ)*mid) ≤ b := by
    rw [← Int.natCast_mul]
    exact (word pSq (by omega)).trans (Nat.sub_le ..)
  have wP : bits ((mid : ℤ)*mid*2^n) ≤ b-1 := by
    simpa [Int.natCast_mul,Int.natCast_pow] using
      (show bits ((mid*mid*2^n : ℕ) : ℤ) ≤ b-1 from word pProd (by omega))
  have w9 : bits ((9 : ℤ)^n) ≤ b-1 := by
    simpa [Int.natCast_pow] using
      (show bits ((9^n : ℕ) : ℤ) ≤ b-1 from word (pow9 n) (by omega))
  have wt : addressBits (2^n) ≤ b := (sizeFromExp le_rfl).trans (by omega)
  have wTwo : bits (2 : ℤ) ≤ b := by change 2 ≤ b; omega
  have eql : ((lo : ℤ)+hi)/2 = (mid : ℤ) := by simp [mid,Int.natCast_ediv]
  have h120 : m 120 = (2 : ℤ)^n := by simpa using cur.twoPow
  have h121 : m 121 = (9 : ℤ)^n := by simpa using cur.ninePow
  have h122 := cur.two
  have h123 := cur.low
  have h126 := cur.high
  have safe : Scalar.checked w.hi b inspect m := by
    simp [inspect,Scalar.checked,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,h120,h121,h122,h123,h126,eql,ws,wMid,wSq,wTwo]
    have wt' : bits ((2 : ℤ)^n) ≤ b := by
      simpa [Int.natCast_pow] using (show bits ((2^n : ℕ) : ℤ) ≤ b from wt)
    omega
  refine ⟨safe.block fit,evalBlock_frame (by (unfold inspect; root_eval)),?_,?_,?_,wMid⟩
  · simp [inspect,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h123,h126,h122,eql]
  · simp [inspect,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h123,h126,h122,h120,h121,eql]
    ring
  · have gap := Random.bits_sub_le _ _ w9 wP
    refine (show bits ((9^n : ℤ) - ((2^n*(mid*mid) : ℕ) : ℤ)) ≤ b-1+1 from ?_).trans (by omega)
    convert gap using 1
    push_cast
    ring

private theorem choose_run {w : Window} {m : Memory} {b n lo hi mid : ℕ}
    (hroom : 256 < w.hi) (fit : b ≤ (w.env 0).width) (h0 : m 10 = 0)
    (hLo : m 123 = lo) (hHi : m 126 = hi) (hMid : m 125 = mid)
    (hGap : m 127 = (9^n : ℤ) - ((2^n*(mid*mid) : ℕ) : ℤ))
    (gapBits : bits (m 127) ≤ b) (midBits : addressBits mid ≤ b) :
    ∃ u h, Charge.Steps w b choose m u h ∧ h ≤ 4 ∧ SameOutside {123,126,ctl} m u ∧
      u 123 = (if 2^n*(mid*mid) < 9^n then mid else lo : ℕ) ∧
      u 126 = (if 2^n*(mid*mid) < 9^n then hi else mid : ℕ) := by
  have z : bits (0 : ℤ) ≤ b := Nat.zero_le _
  by_cases lower : 2^n*(mid*mid) < 9^n
  · have pos : 0 < m 127 := by rw [hGap,sub_pos]; exact_mod_cast lower
    let ops : Ops := [.add 123 125 10]
    have safe : Scalar.checked w.hi b ops m := by unfold ops; root_eval
    refine ⟨_,2,Charge.Steps.ifTrue (r := (127 : Fin 256)) pos hroom (gapBits.trans fit)
      (safe.block fit),by decide,evalBlock_frame (by (unfold ops; root_eval)),?_,?_⟩
    all_goals unfold ops; root_eval
  · have off : ¬0 < m 127 := by
      rw [hGap,sub_pos]
      exact_mod_cast lower
    let ops : Ops := [.add 126 125 10]
    have safe : Scalar.checked w.hi b ops m := by unfold ops; root_eval
    have touch : writesIn {123,126,ctl} ops m := by unfold ops; root_eval
    refine ⟨_,4,Charge.Steps.ifFalse (r := (127 : Fin 256)) off hroom (gapBits.trans fit)
      (safe.block fit),le_rfl,(evalBlock_frame touch).update (by decide) 1,?_,?_⟩
    all_goals unfold ops; root_eval

private theorem search_run {w : Window} {n b : ℕ} (hroom : 256 < w.hi)
    (hb : 8*n+20 ≤ b) (fit : b ≤ (w.env 0).width) :
    ∀ j ≤ 2*n, ∀ {m lo hi}, Cursor n j lo hi m →
      ∃ u k, Charge.Steps w b search m u k ∧ k ≤ 13*j+3 ∧
        SameOutside writes m u ∧ u 126 = Algorithm.k n := by
  intro j
  induction j with
  | zero =>
    intro _ m lo hi cur
    have word : bits (m 124) ≤ (w.env 0).width := by rw [cur.rest]; exact Nat.zero_le _
    have eq := bracket_finish n lo hi cur.bracket
    exact ⟨_,3,Charge.Steps.whileDone (by simp [cur.rest]) hroom word,by omega,
      (SameOutside.refl _ _).update (by decide) 1,by
        simpa [Finsupp.update_apply,show ctl = 256 from rfl,eq] using cur.high⟩
  | succ j ih =>
    intro hJ m lo hi cur
    let mid := (lo+hi)/2
    let lower := 2^n*(mid*mid) < 9^n
    have hb' : Bracket n (2^j) (if lower then mid else lo) (if lower then hi else mid) := by
      have start := cur.bracket
      rw [pow_succ,Nat.mul_comm] at start
      by_cases ht : lower <;> simpa [lower,mid,ht] using bisect n (2^j) lo hi start
    obtain ⟨first,frame,midCell,gap,gapWidth,midWidth⟩ := inspection cur hroom hb fit
    obtain ⟨u,h,next,small,nextFrame,lo',hi'⟩ := choose_run hroom fit
      ((frame _ (by decide)).trans cur.zero) ((frame _ (by decide)).trans cur.low)
      ((frame _ (by decide)).trans cur.high) midCell gap
      (gap.symm ▸ gapWidth) midWidth
    have keep := (frame.mono (by decide : ({125,127} : Finset ℕ) ⊆ writes)).trans
      (nextFrame.mono (by decide : ({123,126,ctl} : Finset ℕ) ⊆ writes))
    have u124 : u 124 = ((j+1 : ℕ) : ℤ) :=
      (nextFrame _ (by decide)).trans ((frame _ (by decide)).trans cur.rest)
    have u9 := (keep _ (by decide : 9 ∉ writes)).trans cur.one
    have jW : addressBits (j+1) ≤ b :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have jW' : bits ((j : ℤ)+1) ≤ b := by exact_mod_cast jW
    have oneW : bits (1 : ℤ) ≤ b := by change 1 ≤ b; omega
    have safe : Scalar.checked w.hi b decrement u := by unfold decrement; root_eval
    have touch : writesIn {124} decrement u := by unfold decrement; root_eval
    let v := (evalBlock decrement u).update ctl 1
    have fv : SameOutside ({124,ctl} : Finset ℕ) u v :=
      ((evalBlock_frame touch).mono (by decide)).update (by decide) 1
    have f := keep.trans (fv.mono (by decide))
    have cur' : Cursor n j (if lower then mid else lo) (if lower then hi else mid) v := by
      refine ⟨?_,?_,?_,(fv _ (by decide)).trans lo',?_,(fv _ (by decide)).trans hi',
        (f _ (by decide)).trans cur.one,(f _ (by decide)).trans cur.zero,hb'⟩
      · exact (fv _ (by decide)).trans ((nextFrame _ (by decide)).trans ((frame _ (by decide)).trans cur.twoPow))
      · exact (fv _ (by decide)).trans ((nextFrame _ (by decide)).trans ((frame _ (by decide)).trans cur.ninePow))
      · exact (fv _ (by decide)).trans ((nextFrame _ (by decide)).trans ((frame _ (by decide)).trans cur.two))
      · unfold v decrement; root_eval
    obtain ⟨out,k,rest,bound,fr,hout⟩ := ih (by omega) cur'
    have pos : 0 < m 124 := by rw [cur.rest]; positivity
    refine ⟨out,_,Charge.Steps.whileMore pos hroom (cur.rest ▸ jW.trans fit)
      (first.seq (next.seq (safe.block fit))) rest,?_,f.trans fr,hout⟩
    simp [decrement]
    omega

private theorem setup_two {w : Window} {m : Memory} {b n : ℕ}
    (room : 256 < w.hi) (limit : 8*n+20 ≤ b) (width : b ≤ (w.env 0).width)
    (dim : m 5 = n) (one : m 9 = 1) (zero : m 10 = 0) :
    ∃ u, Charge.Steps w b (.seq (block (initPower 2)) (Scalar.power 100 101 102)) m u (5*n+6) ∧
      SameOutside writes m u ∧ u 102 = ((2^n : ℕ) : ℤ) := by
  have nW : addressBits n ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have twoW : bits (2 : ℤ) ≤ b := by change 2 ≤ b; omega
  have zeroW : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have pW : addressBits (2^n) ≤ b := (sizeFromExp le_rfl).trans (by omega)
  have safe : Scalar.checked w.hi b (initPower 2) m := by unfold initPower; root_eval
  have touch : writesIn writes (initPower 2) m := by unfold initPower; root_eval
  let v := evalBlock (initPower 2) m
  have h100 : v 100 = 2 := by unfold v initPower; root_eval
  have h101 : v 101 = n := by unfold v initPower; root_eval
  have keep := evalBlock_frame touch
  obtain ⟨u,path,frame,out⟩ := Scalar.power_run
    (base := (100 : Fin 256)) (exp := (101 : Fin 256)) (dst := (102 : Fin 256))
    (by decide) (by decide) (by decide) (by decide) (by decide) (B := 2) (by decide) room
    (by omega) width twoW nW pW h100 h101 ((keep 9 (by decide)).trans one)
  refine ⟨u,?_,keep.trans (frame.mono (by decide)),out⟩
  rw [show 5*n+6 = (initPower 2).length+(5*n+4) by simp [initPower]; omega]
  exact (safe.block width).seq path

private theorem setup_nine {w : Window} {m : Memory} {b n : ℕ}
    (room : 256 < w.hi) (limit : 8*n+20 ≤ b) (width : b ≤ (w.env 0).width)
    (dim : m 5 = n) (one : m 9 = 1) (zero : m 10 = 0) (p2 : m 102 = ((2^n : ℕ) : ℤ)) :
    ∃ u, Charge.Steps w b (.seq (block prepareRoot) (Scalar.power 100 101 102)) m u (5*n+7) ∧
      SameOutside writes m u ∧ u 120 = ((2^n : ℕ) : ℤ) ∧ u 102 = ((9^n : ℕ) : ℤ) := by
  have nW : addressBits n ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have nineW : bits (9 : ℤ) ≤ b := by change 4 ≤ b; omega
  have zeroW : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have w2 : bits ((2 : ℤ)^n) ≤ b := by
    simpa [Int.natCast_pow] using
      (show bits ((2^n : ℕ) : ℤ) ≤ b from (sizeFromExp le_rfl).trans (by omega))
  have w9 : addressBits (9^n) ≤ b := (sizeFromExp (pow9 n)).trans (by omega)
  have w9' : bits ((9 : ℤ)^n) ≤ b := by
    simpa [Int.natCast_pow] using (show bits ((9^n : ℕ) : ℤ) ≤ b from w9)
  have safe : Scalar.checked w.hi b prepareRoot m := by unfold prepareRoot; root_eval
  have touch : writesIn writes prepareRoot m := by unfold prepareRoot; root_eval
  let v := evalBlock prepareRoot m
  have h100 : v 100 = 9 := by unfold v prepareRoot; root_eval
  have h101 : v 101 = n := by unfold v prepareRoot; root_eval
  have h120 : v 120 = ((2^n : ℕ) : ℤ) := by unfold v prepareRoot; root_eval
  have keep := evalBlock_frame touch
  obtain ⟨u,path,frame,out⟩ := Scalar.power_run
    (base := (100 : Fin 256)) (exp := (101 : Fin 256)) (dst := (102 : Fin 256))
    (by decide) (by decide) (by decide) (by decide) (by decide) (B := 9) (by decide) room
    (by omega) width nineW nW w9 h100 h101 ((keep 9 (by decide)).trans one)
  refine ⟨u,?_,keep.trans (frame.mono (by decide)),(frame 120 (by decide)).trans h120,out⟩
  rw [show 5*n+7 = prepareRoot.length+(5*n+4) by simp [prepareRoot]; omega]
  exact (safe.block width).seq path

private theorem start_search {w : Window} {m : Memory} {b n : ℕ}
    (room : 256 < w.hi) (limit : 8*n+20 ≤ b) (width : b ≤ (w.env 0).width)
    (dim : m 5 = n) (one : m 9 = 1) (zero : m 10 = 0)
    (p2 : m 120 = ((2^n : ℕ) : ℤ)) (p9 : m 102 = ((9^n : ℕ) : ℤ)) :
    let u := evalBlock initSearch m
    Charge.Steps w b (block initSearch) m u 5 ∧ SameOutside writes m u ∧
      Cursor n (2*n) 0 (2^(2*n)) u := by
  have nW : addressBits n ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have twoW : bits (2 : ℤ) ≤ b := by change 2 ≤ b; omega
  have zeroW : bits (0 : ℤ) ≤ b := Nat.zero_le _
  have w2 : bits ((2 : ℤ)^n) ≤ b := by
    simpa [Int.natCast_pow] using
      (show bits ((2^n : ℕ) : ℤ) ≤ b from (sizeFromExp le_rfl).trans (by omega))
  have w9 : addressBits (9^n) ≤ b := (sizeFromExp (pow9 n)).trans (by omega)
  have w9' : bits ((9 : ℤ)^n) ≤ b := by
    simpa [Int.natCast_pow] using (show bits ((9^n : ℕ) : ℤ) ≤ b from w9)
  have safe : Scalar.checked w.hi b initSearch m := by unfold initSearch; root_eval
  refine ⟨safe.block width,evalBlock_frame (by (unfold initSearch; root_eval)),?_⟩
  have eqN : (n : ℤ)+n = 2*(n : ℤ) := by ring
  have eqL : (2 : ℤ)^n*(2 : ℤ)^n = 2^(2*n) := by rw [← pow_add]; congr 1; omega
  exact {
    twoPow := by unfold initSearch; root_eval
    ninePow := by unfold initSearch; root_eval
    two := by unfold initSearch; root_eval
    low := by unfold initSearch; root_eval
    rest := by simp [initSearch,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,eqN]
    high := by simp [initSearch,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,p2,eqL]
    one := by unfold initSearch; root_eval
    zero := by unfold initSearch; root_eval
    bracket := bracket_start n }

theorem run {w : Window} {m : Memory} {b n : ℕ}
    (room : 256 < w.hi) (limit : 8*n+20 ≤ b) (width : b ≤ (w.env 0).width)
    (dim : m 5 = n) (one : m 9 = 1) (zero : m 10 = 0) :
    ∃ u j, Charge.Steps w b code m u j ∧ j ≤ 36*n+21 ∧
      SameOutside writes m u ∧ u 126 = Algorithm.k n := by
  obtain ⟨v,path,f1,h2⟩ := setup_two room limit width dim one zero
  obtain ⟨u,more,f2,p2,p9⟩ := setup_nine room limit width
    ((f1 5 (by decide)).trans dim) ((f1 9 (by decide)).trans one)
    ((f1 10 (by decide)).trans zero) h2
  have f := f1.trans f2
  obtain ⟨init,f3,cur⟩ := start_search room limit width
    ((f 5 (by decide)).trans dim) ((f 9 (by decide)).trans one) ((f 10 (by decide)).trans zero) p2 p9
  obtain ⟨last,j,rest,jBound,f4,out⟩ := search_run room limit width (2*n) le_rfl cur
  refine ⟨last,5*n+6+(5*n+7+(5+j)),?_,by omega,f.trans (f3.trans f4),out⟩
  exact path.seq (more.seq (init.seq rest))

end LinftySVP.Layered.Main.Impl.Gamma.Root
