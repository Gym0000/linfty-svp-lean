import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortChoose
import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Sort (Key Buffer MergeAt atRecord chooseLeft rest mergeOne countLeft nextLeft nextRight mergeRegs src middle finish)
open private MV.Sort.shape from LinftySVP.Layered.Impl.ReduceBasis.MVSortMerge
set_option maxRecDepth 12000

private theorem goodHead {W X : ℕ} {xs : List Key} (h : KeysOK W X xs) : HeadOK W X xs.head? := by
  cases xs with
  | nil => intro k mem; simp at mem
  | cons a xs =>
    intro k mem
    obtain rfl : a=k := by simpa using mem
    exact h _ (List.mem_cons_self)

private theorem goodRest {W X : ℕ} {xs : List Key} (h : KeysOK W X xs) (side : Bool) : KeysOK W X (rest side xs) := by
  cases side
  · exact h
  · intro k mem; exact h k (List.mem_of_mem_tail mem)

theorem mergeRun {win : Window} {p q n T X W} (limits : Room p q n T X W)
    (ls rs : List Key) (l r pos : ℕ) (v : Memory)
    (atL : Buffer v (atRecord p l) ls) (atR : Buffer v (atRecord p r) rs)
    (leftFit : l+ls.length≤n) (rightFit : r+rs.length≤n) (outFit : pos+(ls.length+rs.length)≤n)
    (state : Sort.MergeAt v p q l r (l+ls.length) (r+rs.length) pos (ls.length+rs.length))
    (leftKeys : KeysOK W X ls) (rightKeys : KeysOK W X rs) (top : T≤win.hi) (wide : X≤(win.env 0).width) :
    ∃ u k, Steps win (.whilePos countLeft mergeOne) v u k := by
  let lay := limits.layout
  have big := limits.source
  have base := limits.layout.sourceHigh
  have bank : 257≤win.hi := by omega
  have ctrW : bits (v countLeft.val) ≤ (win.env 0).width := state.length ▸ word limits.address wide _ (by omega)
  let dst := atRecord q pos
  by_cases live : 0<ls.length+rs.length
  · let side := chooseLeft ls.head? rs.head?
    let a := rest side ls
    let b := rest (!side) rs
    obtain ⟨present,takeL,takeR,lEq,rEq,stepN,_⟩ := MV.Sort.shape ls rs live
    let k := ls.length+rs.length-1
    have nk : k+1=ls.length+rs.length := by omega
    have st : Sort.MergeAt v p q l r (l+ls.length) (r+rs.length) pos (k+1) := nk ▸ state
    obtain ⟨u,steps,go⟩ := mergeOneRun limits st atL.first atR.first present leftFit rightFit (by omega) (by omega)
      (goodHead leftKeys) (goodHead rightKeys) top wide
    obtain ⟨u',step,vu,picked,cu,remaining⟩ := Sort.merge_one lay st atL.first atR.first present leftFit rightFit (by omega)
    obtain rfl : u=u' := step.memory go
    let e := u.update ctl 1
    have ve : SameOutside (mergeRegs∪Finset.Ico dst (dst+3)) v e := vu.update (Finset.mem_union_left _ (by decide)) 1
    have one : SameOutside (mergeRegs∪Finset.Ico dst (dst+3*1)) v e := by simpa using ve
    have oldL := lay.keep_buffer atL leftFit (show pos+1≤n by omega) one (by decide)
    have oldR := lay.keep_buffer atR rightFit (show pos+1≤n by omega) one (by decide)
    have nextR := oldR.advance (!side) (by intro good; apply takeR; change side=false; simpa using good)
    have lr : Buffer e (atRecord p (nextLeft side l)) a := by simpa [a,nextLeft] using (oldL.advance side takeL)
    have rr : Buffer e (atRecord p (nextRight side r)) b := by cases eqS : side <;> simpa [nextRight,b,eqS] using nextR
    have reg (x : MV.R) (low : x.val∉mergeRegs) := ve x.val (by have := x.isLt; have := lay.destHigh; simp [dst,atRecord,low]; omega)
    have stop : SameOutside {ctl} u e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have sel := picked.reset (by (dsimp [dst,atRecord]; have := lay.destHigh; omega))
    have eq : a.length+b.length=k := by change a.length+b.length+1=ls.length+rs.length at stepN; omega
    have shapeE : Sort.MergeAt e p q (nextLeft side l) (nextRight side r) ((nextLeft side l)+a.length) ((nextRight side r)+b.length)
        (pos+1) (a.length+b.length) := by
      refine ⟨(reg src (by decide)).trans state.src,(reg Sort.dst (by decide)).trans state.dst,sel.l,sel.r,
        ?_,?_,(stop _ (by decide)).trans cu,?_,(reg 44 (by decide)).trans state.literals.1,
        (reg 45 (by decide)).trans state.literals.2.1,(reg 46 (by decide)).trans state.literals.2.2⟩
      · exact (reg middle (by decide)).trans (lEq l ▸ state.middle)
      · exact (reg finish (by decide)).trans (rEq r ▸ state.last)
      · exact (stop _ (by decide)).trans (eq ▸ remaining)
    obtain ⟨z,j,tail⟩ := mergeRun limits a b _ _ _ e lr rr ((lEq l) ▸ leftFit) ((rEq r) ▸ rightFit) (by omega) shapeE
      (goodRest leftKeys side) (goodRest rightKeys (!side)) top wide
    exact ⟨_,_,Steps.whileMore (by rw [state.length]; positivity) bank ctrW go tail⟩
  · exact ⟨_,3,Steps.whileDone (by rw [state.length]; omega) bank ctrW⟩
termination_by ls.length+rs.length
decreasing_by change a.length+b.length<ls.length+rs.length; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
