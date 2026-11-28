import LinftySVP.Layered.Impl.ReduceBasis.MVCountedScanTime
import LinftySVP.Layered.Impl.ReduceBasis.MVSortResult
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
open Algorithm Structured Kit ArrayKernel

theorem straight_bound {t : Text} {u v : Memory} {k : ℕ} (run : Physical t u v)
    (price : SlideStraightCost.price t = some k) : count t u ≤ k := by
  obtain ⟨b,go⟩ := run
  obtain ⟨j,path,_⟩ := go b.window b.fits_window
  rw [of_steps path]
  exact SlideStraightCost.steps price _ _ _ _ path

theorem append_count {xs ys : List Text} {u v z : Memory}
    (a : Physical (seqs xs) u v) (b : Physical (seqs ys) v z) :
    count (seqs (xs++ys)) u = count (seqs xs) u + count (seqs ys) v := by
  obtain ⟨A,first⟩ := a.exact_steps
  obtain ⟨B,second⟩ := b.exact_steps
  let w := (A.join B).window
  obtain ⟨ha,hb⟩ := Budget.fits_join.mp (A.join B).fits_window
  have x := first w ha
  have y := second w hb
  have eq (pc : ℕ) : fragment ctl (lowered (seqs (xs++ys))) pc =
      fragment ctl (lowered (.seq (seqs xs) (seqs ys))) pc :=
    (fragment_append xs ys pc).trans (fragment_seq ..).symm
  have sz : (lowered (seqs (xs++ys))).size = (lowered (.seq (seqs xs) (seqs ys))).size := by
    simpa using congrArg List.length (eq 0)
  have joined : Steps w (seqs (xs++ys)) u z (A.steps+B.steps) := by
    intro st entry
    obtain ⟨last,mem,pc,live,placed⟩ := (x.seq y) st entry
    exact ⟨last,mem,by simpa only [sz] using pc,live,fun prog al hit L fit =>
      placed prog al ((eq st.pc) ▸ hit) L (sz ▸ fit)⟩
  rw [of_steps joined,of_steps x,of_steps y]

theorem seq_skip {t : Text} {a b : Memory} (run : Physical t a b) :
    count (.seq t .skip) a=count t a := by
  rw [seq run (Physical.skip _),skip,Nat.add_zero]

theorem pair_count {t u : Text} {a b c : Memory} (first : Physical t a b) (second : Physical u b c) :
    count (seqs [t,u]) a=count t a+count u b := by
  change count (.seq t (.seq u .skip)) a=_
  rw [seq first (second.seq (Physical.skip _)),seq_skip second]

theorem append_single_count {xs : List Text} {t : Text} {a b c : Memory}
    (prefixRun : Physical (seqs xs) a b) (last : Physical t b c) :
    count (seqs (xs++[t])) a=count (seqs xs) a+count t b := by
  rw [append_count (ys := [t]) prefixRun (last.seq (Physical.skip _))]
  exact congrArg (count (seqs xs) a + ·) (seq_skip last)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
open private shape from LinftySVP.Layered.Impl.ReduceBasis.MVSortMerge
set_option maxRecDepth 10000

/-- Each record copied by the actual stable merge needs at most 38 instructions.
The loop costs three more per record, and three for its final failed test. -/
theorem merge_count {p q n} (lay : Layout p q n) (ls rs : List Key) (l r pos : ℕ) (v : Memory)
    (atL : Buffer v (atRecord p l) ls) (atR : Buffer v (atRecord p r) rs)
    (leftFit : l+ls.length≤n) (rightFit : r+rs.length≤n) (outFit : pos+(ls.length+rs.length)≤n)
    (state : MergeAt v p q l r (l+ls.length) (r+rs.length) pos (ls.length+rs.length)) :
    Executed.count (.whilePos countLeft mergeOne) v ≤ 3+41*(ls.length+rs.length) := by
  let dst := atRecord q pos
  have high : 257<dst := by dsimp [dst,atRecord]; have := lay.destHigh; omega
  by_cases live : 0<ls.length+rs.length
  · let side := chooseLeft ls.head? rs.head?
    let a := rest side ls
    let b := rest (!side) rs
    obtain ⟨present,takeL,takeR,lEq,rEq,stepN,_⟩ := shape ls rs live
    let k := ls.length+rs.length-1
    have nk : k+1=ls.length+rs.length := by omega
    have st : MergeAt v p q l r (l+ls.length) (r+rs.length) pos (k+1) := nk ▸ state
    obtain ⟨u,step,vu,picked,cu,remaining⟩ := merge_one lay st atL.first atR.first present leftFit rightFit (by omega)
    let e := u.update ctl 1
    have ve : SameOutside (mergeRegs∪Finset.Ico dst (dst+3)) v e := vu.update (Finset.mem_union_left _ (by decide)) 1
    have one : SameOutside (mergeRegs∪Finset.Ico dst (dst+3*1)) v e := by simpa using ve
    have oldL := lay.keep_buffer atL leftFit (show pos+1≤n by omega) one (by decide)
    have oldR := lay.keep_buffer atR rightFit (show pos+1≤n by omega) one (by decide)
    have nextL := oldL.advance side takeL
    have nextR := oldR.advance (!side) (by intro good; apply takeR; change side=false; simpa using good)
    have lr : Buffer e (atRecord p (nextLeft side l)) a := by simpa [a,nextLeft] using nextL
    have rr : Buffer e (atRecord p (nextRight side r)) b := by cases eqS : side <;> simpa [nextRight,b,eqS] using nextR
    have reg (x : MV.R) (low : x.val∉mergeRegs) := ve x.val (by have := x.isLt; have := lay.destHigh; simp [dst,atRecord,low]; omega)
    have stop : SameOutside {ctl} u e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have sel := picked.reset high
    have eq : a.length+b.length=k := by change a.length+b.length+1=ls.length+rs.length at stepN; omega
    have shapeE : MergeAt e p q (nextLeft side l) (nextRight side r) ((nextLeft side l)+a.length) ((nextRight side r)+b.length)
        (pos+1) (a.length+b.length) := by
      refine ⟨(reg src (by decide)).trans state.src,(reg Sort.dst (by decide)).trans state.dst,sel.l,sel.r,
        ?_,?_,(stop _ (by decide)).trans cu,?_,(reg 44 (by decide)).trans state.literals.1,
        (reg 45 (by decide)).trans state.literals.2.1,(reg 46 (by decide)).trans state.literals.2.2⟩
      · exact (reg middle (by decide)).trans (lEq l ▸ state.middle)
      · exact (reg finish (by decide)).trans (rEq r ▸ state.last)
      · exact (stop _ (by decide)).trans (eq ▸ remaining)
    have lfit : nextLeft side l+a.length≤n := (lEq l) ▸ leftFit
    have rfit : nextRight side r+b.length≤n := (rEq r) ▸ rightFit
    have ofit : pos+1+(a.length+b.length)≤n := by omega
    obtain ⟨_,tail,_⟩ := merge_path lay a b _ _ _ e lr rr lfit rfit ofit shapeE
    have tailCost := merge_count lay a b _ _ _ e lr rr lfit rfit ofit shapeE
    have on : 0 < v countLeft.val := by rw [state.length]; positivity
    rw [Executed.whileMore on step tail]
    change 3+Executed.count mergeOne v+Executed.count (.whilePos countLeft mergeOne) e ≤ _
    have oneCost := Executed.straight_bound step (k := 38) (by rfl)
    omega
  · rw [Executed.stop (by rw [state.length]; omega)]
    omega
termination_by ls.length+rs.length
decreasing_by change a.length+b.length<ls.length+rs.length; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
