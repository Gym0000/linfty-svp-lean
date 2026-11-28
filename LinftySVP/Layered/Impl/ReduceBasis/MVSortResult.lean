import LinftySVP.Layered.Impl.ReduceBasis.MVSortPass

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def sortWrites (p q len : ℕ) := passRegs∪(Finset.Ico p (p+3*len)∪Finset.Ico q (q+3*len))
theorem writes_flip (p q len : ℕ) : sortWrites q p len=sortWrites p q len := by
  unfold sortWrites; rw [Finset.union_comm (Finset.Ico q _)]

structure Returned (v : Memory) (p q : ℕ) (xs : List Key) : Prop where
  data : ∃ a b : ℕ, ((a=p ∧ b=q) ∨ (a=q ∧ b=p)) ∧
    v src.val=(a : ℤ) ∧ v dst.val=(b : ℤ) ∧ Buffer v a xs

theorem Returned.swap {v p q xs} (s : Returned v p q xs) : Returned v q p xs := by
  obtain ⟨a,b,j,x,y,z⟩ := s.data
  exact ⟨a,b,j.symm,x,y,z⟩

theorem passes_path {p q n'} (lay : Layout p q n') (w : ℕ) (pos : 0<w) (rs : List (List Key)) (v : Memory)
    (proper : Proper w rs) (size : rs.flatten.length=n') (srcBuf : Buffer v p rs.flatten) (h : PassAt v p q n' w) :
    ∃ u, Physical (.whilePos passing pass) v u ∧ SameOutside (sortWrites p q n') v u ∧ Returned u p q (reduceRuns rs) := by
  let D := sortWrites p q n'
  have ctlD : ctl∈D := Finset.mem_union_left _ (by decide)
  by_cases active : w<n'
  · obtain ⟨b,step,vb,out,shape⟩ := pass_path lay rs h proper size srcBuf
    let e := b.update ctl 1
    have reset : SameOutside {ctl} b e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have head : PassAt e q p n' (w+w) := ⟨(reset _ (by decide)).trans shape.src,(reset _ (by decide)).trans shape.dst,
      (reset _ (by decide)).trans shape.n,(reset _ (by decide)).trans shape.span,(reset _ (by decide)).trans shape.passing,
      local_literals (reset.mono (by decide : ({ctl} : Finset ℕ)⊆locals 207)) shape.lit⟩
    have data := out.keep reset (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.destHigh; change i∉({256} : Finset ℕ); simp; omega)
    obtain ⟨u,tail,eu,last⟩ := passes_path lay.flip (w+w) (by omega) (mergeRuns rs) e (Proper.paired rs proper)
      ((mergeRuns_length rs).trans size) data head
    rw [writes_flip] at eu
    have sub : passWrites q n'⊆D := Finset.union_subset_union (by rfl) Finset.subset_union_right
    exact ⟨_,Physical.more (by rw [h.passing]; omega) step tail,((vb.mono sub).update ctlD 1).trans eu,
      (preserved rs) ▸ last.swap⟩
  · have sorted := Proper.closed rs proper (by omega)
    have reset : SameOutside {ctl} v (v.update ctl 1) := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    refine ⟨_,Physical.stop (by rw [h.passing]; omega),(SameOutside.refl _ _).update ctlD 1,
      ⟨p,q,Or.inl ⟨rfl,rfl⟩,(reset _ (by decide)).trans h.src,(reset _ (by decide)).trans h.dst,?_⟩⟩
    rw [sorted]
    exact srcBuf.keep reset (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.sourceHigh; change i∉({256} : Finset ℕ); simp; omega)
termination_by n'-w
decreasing_by omega

theorem code_path {p q : ℕ} (xs : List Key) (lay : Layout p q xs.length) (v : Memory)
    (srcPtr : v src.val=(p : ℤ)) (dstPtr : v dst.val=(q : ℤ)) (len : v n.val=(xs.length : ℤ)) (lit : Literals v)
    (input : Buffer v p xs) : ∃ u, Physical code v u ∧ SameOutside (sortWrites p q xs.length) v u ∧ Returned u p q (xs.mergeSort order) := by
  let os : Ops := [.const span 1,.sub passing n span]
  let b := evalBlock os v
  obtain ⟨init, vb⟩ := Physical.blockFrame os v {211,225}
  have nV : v 206=(xs.length : ℤ) := len
  have start : b span.val=1 ∧ b passing.val=(xs.length : ℤ)-1 := by
    simp [b,os,span,passing,n,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nV]
  have prep : PassAt b p q xs.length 1 := ⟨(vb _ (by decide)).trans srcPtr,(vb _ (by decide)).trans dstPtr,
    (vb _ (by decide)).trans len,start.1,start.2,local_literals (vb.mono (by decide : ({211,225} : Finset ℕ)⊆locals 226)) lit⟩
  have data := input.keep vb (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.sourceHigh; simp; omega)
  obtain ⟨u,run,bu,out⟩ := passes_path lay 1 (by decide) (singles xs) b (singles_proper xs) (by simp) (by simpa using data) prep
  exact ⟨_,init.seq (run.seq (Physical.skip _)),(vb.mono ((show ({211,225} : Finset ℕ)⊆passRegs by decide).trans Finset.subset_union_left)).trans bu,
    singleton_order xs ▸ out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
