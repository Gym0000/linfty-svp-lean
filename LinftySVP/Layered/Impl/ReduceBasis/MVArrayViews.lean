import LinftySVP.Layered.Impl.ReduceBasis.MVPopFold

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words facts)

theorem array_buffers (v : Memory) (p m d : ℕ) (base : v arena.val=(p : ℤ))
    (n : v rows.val=(m : ℤ)) (dim : v rank.val=(d : ℤ)) (lit : Literals v) :
    ∃ u, Physical buffers v u ∧ SameOutside {49,169,170,171} v u ∧ u current.val=(p : ℤ) ∧
      u residual.val=((p+d : ℕ) : ℤ) ∧ u trial.val=((p+d+2*m : ℕ) : ℤ) := by
  let os : Ops := [mov current arena,.add residual current rank,.add aux rows rows,.add trial residual aux]
  obtain ⟨go, fr⟩ := Physical.blockFrame os v {49,169,170,171}
  change v 168=(p : ℤ) at base
  change v 160=(m : ℤ) at n
  change v 161=(d : ℤ) at dim
  refine ⟨_,go,fr,?_,?_,?_⟩ <;> simp [os,mov,zero,arena,current,residual,trial,aux,rows,rank,evalBlock,
    Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit.1,base,n,dim] <;> ring

theorem CoeffAt.bank {d v a p D} {z : Coeff d} (h : CoeffAt v p z) (f : SameOutside D v a)
    (room : D⊆Face.bankArea) : CoeffAt a p z := by
  rcases h with e|⟨hp,val⟩
  · exact Or.inl e
  · exact Or.inr ⟨hp,fun i => (f _ (fun hit => by have := room hit; simp [Face.bankArea] at this; omega)).trans (val i)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
