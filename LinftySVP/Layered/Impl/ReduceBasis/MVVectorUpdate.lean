import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem fillZero_path {d : ℕ} (dst : R) (p : ℕ) (m : Memory) (hi : 257<p) (dh : 120≤dst.val)
    (base : m dst.val=(p : ℤ)) (dim : m rank.val=(d : ℤ)) (lit : Literals m) :
    ∃ u, Physical (fillZero dst) m u ∧ SameOutside (vecTemps ∪ words p d) m u ∧ CoeffAt u p (0 : Coeff d) := by
  refine vectorOutput hi (vectorLoop p hi (0 : Coeff d) _ m dim lit ?_)
  intro i a fr idx
  obtain ⟨u,st,f,out⟩ := setZ_path dst 116 zero a p i.val 0 ((outside_cursor hi fr dst dh).trans base)
    idx (vector_literals hi fr lit).1 (by decide)
  exact ⟨u,st,f.mono (vectorCellWrites _),out⟩

theorem subScaled_path {d} (dst src scale : R) (p sp : ℕ) (x y : Coeff d) (s : ℤ) (m : Memory) (hi : 257<p)
    (dh : 120≤dst.val) (sh : 120 ≤ src.val) (scaleH : 120 ≤ scale.val)
    (base : m dst.val=(p : ℤ)) (source : m src.val=(sp : ℤ)) (factor : m scale.val=s)
    (dim : m rank.val=(d : ℤ)) (lit : Literals m) (rx : CoeffAt m p x) (ry : CoeffAt m sp y)
    (safe : ReadableDuring sp p d) :
    ∃ u, Physical (subScaled dst src scale) m u ∧ SameOutside (vecTemps ∪ words p d) m u ∧ CoeffAt u p (x-s•y) := by
  refine vectorOutput hi (vectorLoop p hi (x-s•y) _ m dim lit ?_)
  intro i v fr ix
  obtain ⟨a,b,getX,getY,vb,xx,yval⟩ :=
    fetchPairDuring hi dst src dh sh base source rx ry i (ReadableDuring.self p d) safe fr ix
  have coeff := (outside_cursor hi (extendVectorFrame fr vb) scale scaleH).trans factor
  let os : Ops := [.mul 119 119 scale,.sub 118 118 119]
  let c := evalBlock os b
  obtain ⟨combine,bc⟩ := Physical.blockFrame os b vecBodyTemps
  have value : c 118=(x-s•y) i := by
    simp [c,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xx,yval,coeff,mul_comm]
  obtain ⟨u,set,frame,out⟩ := storeDuring hi dst dh base fr (vb.trans bc) ix value
  exact ⟨u,getX.seq (getY.seq (combine.seq (set.seq (Physical.skip _)))),frame,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
