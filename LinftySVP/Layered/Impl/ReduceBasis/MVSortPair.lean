import LinftySVP.Layered.Impl.ReduceBasis.MVSortMerge

import LinftySVP.Layered.Impl.ReduceBasis.MVSequence

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def clampParts (reg start : R) := [op (.add reg start span),ifLT n reg (op (mov reg n)) .skip]
private theorem clamp_path (reg start : R) (v : Memory) (i w size : ℕ) (h : v start.val=(i : ℤ))
    (width : v span.val=(w : ℤ)) (cap : v n.val=(size : ℤ)) (zero : v MV.zero.val=0)
    (nr : reg.val≠n.val) (high : 49<reg.val) :
    ∃ b, Physical (seqs (clampParts reg start)) v b ∧ SameOutside {reg.val,47,ctl} v b ∧ b reg.val=(min (i+w) size : ℕ) := by
  let sum : I := .add reg start span
  let a := (sum.lower bank 0).eval v false
  have add := Physical.instruction sum v (by simp [sum,Named.Op.lower])
  have f : SameOutside {reg.val} v a := by
    simpa [a,sum,Named.Op.lower,bank,Op.eval] using (SameOutside.refl ({reg.val} : Finset ℕ) v).update (Finset.mem_singleton_self _) (v start.val+v span.val)
  have val : a reg.val=((i+w : ℕ) : ℤ) := by simp [a,sum,Named.Op.lower,bank,Op.eval,h,width]
  have lim := (f n.val (by simp [Ne.symm nr])).trans cap
  let D : Finset ℕ := {reg.val,47,ctl}
  have C : ∃ c, Physical (ifLT n reg (op (mov reg n)) .skip) a c ∧ SameOutside D a c ∧ c reg.val=(min (i+w) size : ℕ) := by
    have nc : reg.val≠ctl := by have := reg.isLt; change _≠256; omega
    apply ifLT_path lim val (by simp [D]) (by simp [D]) (fun _ x => by simpa [Finsupp.update_apply,nc] using x)
    · intro take b ab
      have hlt : size < i+w := by exact_mod_cast take
      have step := Physical.instruction (mov reg n) b (by simp [mov,Named.Op.lower])
      have bn := (ab _ (by decide : n.val∉({47} : Finset ℕ))).trans lim
      have zz := (ab 44 (by decide)).trans ((f 44 (by simp; omega)).trans zero)
      refine ⟨_,step,?_,?_⟩
      · simpa [mov,MV.zero,Named.Op.lower,bank,Op.eval] using
          (SameOutside.refl D b).update (by simp [D] : reg.val∈D) (b n.val+b 44)
      · simpa [mov,MV.zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zz,min_eq_right hlt.le] using bn
    · intro stay b ab
      have le : i+w ≤ size := by omega
      exact ⟨b,Physical.skip b,SameOutside.refl _ _,by
        simpa [min_eq_left le] using (ab reg.val (by simp; omega)).trans val⟩
  obtain ⟨b,choose,ab,out⟩ := C
  exact ⟨b,add.seq (choose.seq (Physical.skip _)),(f.mono (by simp [D])).trans ab,out⟩

def pairRegs := mergeRegs∪{212,213,214,215,218,219,220,224}
structure PairAt (v : Memory) (p q n' w pos : ℕ) : Prop where
  src : v Sort.src.val=(p : ℤ)
  dst : v Sort.dst.val=(q : ℤ)
  n : v Sort.n.val=(n' : ℤ)
  span : v Sort.span.val=(w : ℤ)
  first : v Sort.first.val=(pos : ℤ)
  lit : Literals v

theorem pair_path {p q n'} (lay : Layout p q n') (L R' : List Key) (w pos : ℕ) (v : Memory) (h : PairAt v p q n' w pos)
    (leftBuf : Buffer v (atRecord p pos) L) (rightBuf : Buffer v (atRecord p (pos+L.length)) R')
    (split : min (pos+w) n'=pos+L.length) (stop : min (pos+L.length+w) n'=pos+L.length+R'.length) :
    let endAt := pos+L.length+R'.length
    ∃ u, Physical pair v u ∧ SameOutside (pairRegs∪Finset.Ico (atRecord q pos) (atRecord q endAt)) v u ∧
      Buffer u (atRecord q pos) (meld L R') ∧ u first.val=(endAt : ℤ) ∧ u merging.val=((n'-endAt : ℕ) : ℤ) := by
  intro endAt
  let mid := pos+L.length
  obtain ⟨a,leftInit,va,middleVal⟩ := clamp_path middle first v pos w n' h.first h.span h.n h.lit.1 (by decide) (by decide)
  have middleA : a middle.val=(mid : ℤ) := by simpa only [mid,split] using middleVal
  obtain ⟨b,rightInit,ab,lastVal⟩ := clamp_path finish middle a mid w n' middleA ((va _ (by decide)).trans h.span)
    ((va _ (by decide)).trans h.n) ((va 44 (by decide)).trans h.lit.1) (by decide) (by decide)
  let os : Ops := [mov left first,mov right middle,mov cursor first,.sub countLeft finish first]
  let c := evalBlock os b
  obtain ⟨init, bc⟩ := Physical.blockFrame os b {215,218,219,220}
  let A : Finset ℕ := {47,213,214,ctl}
  have vb : SameOutside A v b := (va.mono (by decide)).trans (ab.mono (by decide))
  let B := A ∪ ({215,218,219,220} : Finset ℕ)
  have vc : SameOutside B v c := (vb.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
  have f : b 212=(pos : ℤ) := (vb _ (by decide)).trans h.first
  have m : b 213=(mid : ℤ) := (ab _ (by decide)).trans middleA
  have e : b 214=(endAt : ℤ) := by
    change b 214=↑(min (mid+w) n') at lastVal; simpa only [mid,endAt,stop] using lastVal
  have zz := (vb 44 (by decide)).trans h.lit.1
  have values : c left.val=(pos : ℤ) ∧ c right.val=(mid : ℤ) ∧ c cursor.val=(pos : ℤ) ∧ c countLeft.val=((L.length+R'.length : ℕ) : ℤ) := by
    simp [c,os,mov,MV.zero,left,right,cursor,countLeft,first,middle,finish,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,zz,f,m,e,endAt]; ring
  have state : MergeAt c p q pos mid (pos+L.length) (mid+R'.length) pos (L.length+R'.length) :=
    ⟨(vc _ (by decide)).trans h.src,(vc _ (by decide)).trans h.dst,values.1,values.2.1,(bc _ (by decide)).trans m,
      (bc _ (by decide)).trans e,values.2.2.1,values.2.2.2,local_literals (vc.mono (by decide : B⊆locals 221)) h.lit⟩
  have keepBuf {i xs} (q : Buffer v (atRecord p i) xs) : Buffer c (atRecord p i) xs := q.keep vc (by
    intro a hit w; have lo := (Finset.mem_Ico.mp hit).1
    have u := (show B⊆Finset.Ico 10 257 by decide) w; simp at u; dsimp [atRecord] at lo; have := lay.sourceHigh; omega)
  have cap : endAt≤n' := by dsimp [endAt]; rw [← stop]; exact Nat.min_le_right _ _
  obtain ⟨u,merge,cu,out⟩ := merge_path lay L R' pos mid pos c (keepBuf leftBuf) (keepBuf rightBuf)
    (by omega) cap (by dsimp [endAt] at cap; omega) state
  let tail : Ops := [mov first finish,.sub merging n first]
  let b := evalBlock tail u
  obtain ⟨last, ub⟩ := Physical.blockFrame tail u {212,224}
  have reg (x : MV.R) (free : x.val∉mergeRegs) := cu x.val (by have := x.isLt; have := lay.destHigh; simp [atRecord,free]; omega)
  have nn : u 206=(n' : ℤ) := (reg n (by decide)).trans ((vc _ (by decide)).trans h.n)
  have en : u 214=(endAt : ℤ) := (reg finish (by decide)).trans ((bc _ (by decide)).trans e)
  have oz : u 44=0 := (reg 44 (by decide)).trans state.literals.1
  let D := pairRegs∪Finset.Ico (atRecord q pos) (atRecord q endAt)
  have address : atRecord q pos+3*(L.length+R'.length)=atRecord q endAt := by dsimp [atRecord,endAt]; ring
  have fr : SameOutside D v b := ((vc.mono ((show B⊆pairRegs by decide).trans Finset.subset_union_left)).trans
    (cu.mono (by rw [address]; exact Finset.union_subset_union (by decide : mergeRegs⊆pairRegs) (by rfl)))).trans
    (ub.mono ((show ({212,224} : Finset ℕ)⊆pairRegs by decide).trans Finset.subset_union_left))
  let tailParts : List Text := [block os,.whilePos countLeft mergeOne,block tail]
  have rest := Physical.append (xs := clampParts middle first) (ys := clampParts finish middle)
    leftInit rightInit
  refine ⟨_,Physical.append (xs := clampParts middle first++clampParts finish middle) (ys := tailParts) rest
    (init.seq (merge.seq (last.seq (Physical.skip _)))),fr,out.keep ub (by
      intro j hit; have lo := (Finset.mem_Ico.mp hit).1; have := lay.destHigh; dsimp [atRecord] at lo; simp; omega),?_,?_⟩
  · simp [b,tail,first,finish,merging,n,mov,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,en,oz]
  · simp [b,tail,first,finish,merging,n,mov,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,en,nn,oz]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
