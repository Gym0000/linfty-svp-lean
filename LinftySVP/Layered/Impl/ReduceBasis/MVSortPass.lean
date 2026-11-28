import LinftySVP.Layered.Impl.ReduceBasis.MVSortPairs

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def passRegs := pairRegs ∪ {204,205,211,225,226}
def passWrites (q n' : ℕ) := passRegs∪Finset.Ico q (q+3*n')
structure PassAt (v : Memory) (p q n' w : ℕ) : Prop where
  src : v Sort.src.val=(p : ℤ)
  dst : v Sort.dst.val=(q : ℤ)
  n : v Sort.n.val=(n' : ℤ)
  span : v Sort.span.val=(w : ℤ)
  passing : v Sort.passing.val=(n' : ℤ)-(w : ℤ)
  lit : Literals v

theorem pass_path {p q n' w v} (lay : Layout p q n') (rs : List (List Key)) (h : PassAt v p q n' w)
    (proper : Proper w rs) (size : rs.flatten.length=n') (data : Buffer v p rs.flatten) :
    ∃ u, Physical pass v u ∧ SameOutside (passWrites q n') v u ∧
      Buffer u q (mergeRuns rs).flatten ∧ PassAt u q p n' (w+w) := by
  let init : Ops := [.const first 0,mov merging n]
  let a := evalBlock init v
  obtain ⟨step, va⟩ := Physical.blockFrame init v {212,224}
  have zn : v 44=0 := h.lit.1
  have cap : v 206=(n' : ℤ) := h.n
  have start : a first.val=0 ∧ a merging.val=(n' : ℤ) := by
    simp [a,init,mov,first,merging,n,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zn,cap]
  have head : PairAt a p q n' w 0 := ⟨(va _ (by decide)).trans h.src,(va _ (by decide)).trans h.dst,
    (va _ (by decide)).trans h.n,(va _ (by decide)).trans h.span,start.1,
    local_literals (va.mono (by decide : ({212,224} : Finset ℕ)⊆locals 225)) h.lit⟩
  have input : Buffer a (atRecord p 0) rs.flatten := by
    simpa [atRecord] using data.keep va (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.sourceHigh; simp; omega)
  obtain ⟨b,go,ab,sorted⟩ := pairs_path lay rs w 0 a proper (by simpa using size) input head (by simpa using start.2)
  have fr : SameOutside (pairRegs∪Finset.Ico q (q+3*n')) a b := by simpa [atRecord] using ab
  have keep (i : R) (no : i.val∉pairRegs) := fr i.val (by have := i.isLt; have := lay.destHigh; simp [no]; omega)
  have pB : b 204=(p : ℤ) := (keep src (by decide)).trans head.src
  have qB : b 205=(q : ℤ) := (keep dst (by decide)).trans head.dst
  have nB : b 206=(n' : ℤ) := (keep n (by decide)).trans head.n
  have wB : b 211=(w : ℤ) := (keep span (by decide)).trans head.span
  have zB : b 44=0 := (keep 44 (by decide)).trans head.lit.1
  let finish : Ops := [mov 226 src,mov src dst,mov dst 226,.add span span span,.sub passing n span]
  let u := evalBlock finish b
  let D : Finset ℕ := {204,205,211,225,226}
  obtain ⟨last, bu⟩ := Physical.blockFrame finish b D
  have f : SameOutside (passWrites q n') v u :=
    ((va.mono ((show ({212,224} : Finset ℕ)⊆passRegs by decide).trans Finset.subset_union_left)).trans
      (fr.mono (Finset.union_subset_union (by decide : pairRegs⊆passRegs) (by rfl)))).trans
      (bu.mono ((show D⊆passRegs by decide).trans Finset.subset_union_left))
  have output : Buffer u q (mergeRuns rs).flatten := by
    have out : Buffer b q (mergeRuns rs).flatten := by simpa [atRecord] using sorted
    exact out.keep bu (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.destHigh; simp [D]; omega)
  refine ⟨_,step.seq (go.seq (last.seq (Physical.skip _))),f,output,?_,?_,(bu _ (by decide)).trans nB,?_,?_,
    (bu _ (by decide)).trans zB,(bu _ (by decide)).trans ((keep 45 (by decide)).trans head.lit.2.1),
    (bu _ (by decide)).trans ((keep 46 (by decide)).trans head.lit.2.2)⟩ <;>
    simp [u,finish,mov,src,dst,span,passing,n,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pB,qB,nB,wB,zB]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
