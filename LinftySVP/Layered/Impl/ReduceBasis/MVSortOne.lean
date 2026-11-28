import LinftySVP.Layered.Impl.ReduceBasis.MVSortPick

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 8000

structure Layout (p q n : ℕ) : Prop where
  sourceHigh : 257<p
  destHigh : 257<q
  apart : p+3*n≤q ∨ q+3*n≤p

theorem Layout.flip {p q n} (h : Layout p q n) : Layout q p n := ⟨h.destHigh,h.sourceHigh,h.apart.symm⟩
theorem Layout.records {p q n} (h : Layout p q n) {i j : ℕ} (hi : i<n) (hj : j<n) :
    atRecord p i+3≤atRecord q j ∨ atRecord q j+3≤atRecord p i := by rcases h.apart with e|e <;> simp [atRecord] <;> omega

structure MergeAt (v : Memory) (p q l r mid endAt pos count : ℕ) : Prop where
  src : v Sort.src.val=(p : ℤ)
  dst : v Sort.dst.val=(q : ℤ)
  left : v Sort.left.val=(l : ℤ)
  right : v Sort.right.val=(r : ℤ)
  middle : v Sort.middle.val=(mid : ℤ)
  last : v Sort.finish.val=(endAt : ℤ)
  cursor : v Sort.cursor.val=(pos : ℤ)
  length : v countLeft.val=(count : ℤ)
  literals : Literals v

def mergeRegs := chooseRegs ∪ {223,219,220}

theorem merge_one {m p q n l r mid hi pos k x y} (layout : Layout p q n)
    (s : MergeAt m p q l r mid hi pos (k+1)) (srcL : Head m p l mid x) (srcR : Head m p r hi y)
    (present : x≠none ∨ y≠none) (limL : mid≤n) (limR : hi≤n) (limOut : pos<n) :
    let b := chooseLeft x y
    let put := atRecord q pos
    ∃ u, Physical mergeOne m u ∧ SameOutside (mergeRegs∪Finset.Ico put (put+3)) m u ∧
      Merged u put (nextLeft b l) (nextRight b r) (selected x y) ∧
      u cursor.val=((pos+1 : ℕ) : ℤ) ∧ u countLeft.val=(k : ℤ) := by
  intro side put
  have high : 257<put := by dsimp [put,atRecord]; have := layout.destHigh; omega
  obtain ⟨a,prep,ma,w⟩ := address_path wp dst cursor m q pos s.dst s.cursor (by decide) (by decide)
  have cur : Cursors a p l r put := ⟨(ma _ (by decide)).trans s.src,(ma _ (by decide)).trans s.left,
    (ma _ (by decide)).trans s.right,w,local_literals (ma.mono (by decide : ({48,wp.val} : Finset ℕ)⊆locals 224)) s.literals⟩
  obtain ⟨v,choose,av,ret⟩ := choose_path cur layout.sourceHigh high mid hi ((ma _ (by decide)).trans s.middle) ((ma _ (by decide)).trans s.last)
    (srcL.bank layout.sourceHigh ma (by decide)) (srcR.bank layout.sourceHigh ma (by decide)) present
    (by intro h; cases x with
        | none => contradiction
        | some z => exact layout.records (srcL.1.trans_le limL) limOut)
    (by intro h; cases y with
        | none => contradiction
        | some z => exact layout.records (srcR.1.trans_le limR) limOut)
  let os : Ops := [inc cursor,dec countLeft]
  let u := evalBlock os v
  obtain ⟨tick, vu⟩ := Physical.blockFrame os v {219,220}
  have reg (i : R) (free : i.val∉chooseRegs) := av i.val (by have := i.isLt; have := layout.destHigh; simp [choiceWrites,free,put,atRecord]; omega)
  have posV : v 219=(pos : ℤ) := (reg cursor (by decide)).trans ((ma _ (by decide)).trans s.cursor)
  have leftV : v 220=((k+1 : ℕ) : ℤ) := (reg countLeft (by decide)).trans ((ma _ (by decide)).trans s.length)
  have oneV : v 45=1 := (reg 45 (by decide)).trans ((ma 45 (by decide)).trans s.literals.2.1)
  let D := mergeRegs∪Finset.Ico put (put+3)
  have f : SameOutside D m u :=
    (((ma.mono ((show ({48,wp.val} : Finset ℕ)⊆mergeRegs by decide).trans Finset.subset_union_left)).trans
      (av.mono (Finset.union_subset_union (by decide : chooseRegs⊆mergeRegs) (by rfl)))).trans
      (vu.mono ((show ({219,220} : Finset ℕ)⊆mergeRegs by decide).trans Finset.subset_union_left)))
  refine ⟨_,prep.seq (choose.seq (tick.seq (Physical.skip _))),f,
    ⟨ret.data.bank high vu (by decide),(vu _ (by decide)).trans ret.l,(vu _ (by decide)).trans ret.r⟩,?_,?_⟩ <;>
      simp [u,os,inc,dec,one,cursor,countLeft,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,posV,leftV,oneV]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
