import LinftySVP.Layered.Impl.ReduceBasis.MVSortOne

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 8000

def rest (pick : Bool) (xs : List Key) := if pick then xs.tail else xs

private theorem shape (ls rs : List Key) (live : 0<ls.length+rs.length) :
    let side := chooseLeft ls.head? rs.head?
    let a := rest side ls
    let b := rest (!side) rs
    (ls.head?≠none ∨ rs.head?≠none) ∧ (side=true → ls≠[]) ∧ (side=false → rs≠[]) ∧
    (∀ i, nextLeft side i+a.length=i+ls.length) ∧ (∀ j, nextRight side j+b.length=j+rs.length) ∧
    a.length+b.length+1=ls.length+rs.length ∧ meld ls rs=selected ls.head? rs.head?::meld a b := by
  cases ls <;> cases rs
  case' cons.cons x xs y ys => by_cases cmp : x.1≤y.1
  all_goals simp_all [chooseLeft,rest,nextLeft,nextRight,meld,order,selected,List.cons_merge_cons,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  simp [not_le_of_gt cmp,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem Buffer.first {m p i xs} (buf : Buffer m (atRecord p i) xs) : Head m p i (i+xs.length) xs.head? := by
  cases xs with
  | nil => simp [Head]
  | cons x xs => exact ⟨by simp,buf.head⟩

theorem Buffer.advance {m p i xs} (buf : Buffer m (atRecord p i) xs) (pick : Bool) (ok : pick=true → xs≠[]) :
    Buffer m (atRecord p (if pick then i+1 else i)) (rest pick xs) := by
  cases pick with
  | false => exact buf
  | true =>
    cases xs with
    | nil => exact False.elim (ok rfl rfl)
    | cons x xs => simpa [atRecord,Nat.mul_add,Nat.add_assoc,rest] using buf.tail

theorem Layout.keep_buffer {p q n m v R a pos k xs} (lay : Layout p q n) (buf : Buffer m (atRecord p a) xs)
    (srcFit : a+xs.length≤n) (outFit : pos+k≤n) (fr : SameOutside (R∪Finset.Ico (atRecord q pos) (atRecord q pos+3*k)) m v)
    (low : R⊆Finset.Ico 10 257) : Buffer v (atRecord p a) xs := by
  apply buf.keep fr
  intro i h; obtain ⟨l,u⟩ := Finset.mem_Ico.mp h; simp [atRecord] at l u
  have high := lay.sourceHigh
  refine Finset.notMem_union.mpr ⟨fun x => ?_,fun x => ?_⟩
  · have bound := (Finset.mem_Ico.mp (low x)).2; omega
  · obtain ⟨b,e⟩ := Finset.mem_Ico.mp x; simp [atRecord] at b e; rcases lay.apart with apart|apart <;> omega

theorem merge_path {p q n} (lay : Layout p q n) (ls rs : List Key) (l r pos : ℕ) (v : Memory)
    (atL : Buffer v (atRecord p l) ls) (atR : Buffer v (atRecord p r) rs)
    (leftFit : l+ls.length≤n) (rightFit : r+rs.length≤n) (outFit : pos+(ls.length+rs.length)≤n)
    (state : MergeAt v p q l r (l+ls.length) (r+rs.length) pos (ls.length+rs.length)) :
    let dst := atRecord q pos
    ∃ u, Physical (.whilePos countLeft mergeOne) v u ∧ SameOutside (mergeRegs∪Finset.Ico dst (dst+3*(ls.length+rs.length))) v u ∧
      Buffer u dst (meld ls rs) := by
  intro dst
  let D := mergeRegs∪Finset.Ico dst (dst+3*(ls.length+rs.length))
  have ctlD : ctl∈D := Finset.mem_union_left _ (by decide)
  have high : 257<dst := by dsimp [dst,atRecord]; have := lay.destHigh; omega
  by_cases live : 0<ls.length+rs.length
  · let side := chooseLeft ls.head? rs.head?
    let a := rest side ls
    let b := rest (!side) rs
    let old := selected ls.head? rs.head?
    obtain ⟨present,takeL,takeR,lEq,rEq,stepN,mergeEq⟩ := shape ls rs live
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
    obtain ⟨w,tail,ew,out⟩ := merge_path lay a b (nextLeft side l) (nextRight side r) (pos+1) e lr rr
      (lEq l ▸ leftFit) (rEq r ▸ rightFit) (by omega) shapeE
    have dstEq : atRecord q (pos+1)=dst+3 := by simp [dst,atRecord,Nat.mul_add,Nat.add_assoc]
    have first : Record w dst old := sel.data.keep ew (by
      intro j hj
      have low : dst+j∉mergeRegs := fun h => by have := (show mergeRegs⊆Finset.Ico 10 257 by decide) h; simp at this; omega
      apply Finset.notMem_union.mpr; refine ⟨low,fun h => ?_⟩; have lo := (Finset.mem_Ico.mp h).1; rw [dstEq] at lo; omega)
    have front : mergeRegs∪Finset.Ico dst (dst+3)⊆D := Finset.union_subset_union (by rfl) (by
      intro j h; obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h; exact Finset.mem_Ico.mpr ⟨lo,by omega⟩)
    have back : mergeRegs∪Finset.Ico (atRecord q (pos+1)) (atRecord q (pos+1)+3*(a.length+b.length))⊆D := Finset.union_subset_union (by rfl) (by
      intro j h; rw [dstEq] at h; obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    have on : 0 < v countLeft.val := by rw [state.length]; positivity
    refine ⟨w,Physical.more on step tail,(ve.mono front).trans (ew.mono back),?_⟩
    rw [mergeEq]; exact Buffer.cons first (dstEq ▸ out)
  · obtain rfl : ls=[] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : rs=[] := by simpa using live
    have off : ¬0 < v countLeft.val := by simp [state.length]
    exact ⟨_,Physical.stop off,(SameOutside.refl _ _).update ctlD 1,by simp [Buffer,meld]⟩
termination_by ls.length+rs.length
decreasing_by change a.length+b.length<ls.length+rs.length; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
