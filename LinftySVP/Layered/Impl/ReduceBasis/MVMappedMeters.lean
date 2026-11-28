import LinftySVP.Layered.Impl.ReduceBasis.MVMappedSelect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
open SlideWire (word changeGrid)

def joinWrites : Finset ℕ := {154,216,217,ctl}
theorem join_path (old pk x y : ℕ) (u : Memory) (ops : u 253=(old : ℤ)) (peak : u 254=(pk : ℤ))
    (cash : Ledger u x y) (zero : u 44=0) :
    ∃ v, Physical joinCost u v ∧ SameOutside joinWrites u v ∧ Ledger v (old+x) (max pk y) := by
  let os : Ops := [.add 216 216 253,.sub 154 254 217]
  let a := evalBlock os u
  have boot := Physical.blockRun os u (by simp [os,Named.Op.lower])
  have fr : SameOutside ({216,154} : Finset ℕ) u a := evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have pre : a 216=((old+x : ℕ) : ℤ) ∧ a 154=(pk : ℤ)-y := by
    have h : u 216=(x : ℤ) := cash.1
    have g : u 217=(y : ℤ) := cash.2
    simp [a,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h,g,ops,peak,add_comm]
  have sub : ({216,154} : Finset ℕ)⊆joinWrites := by decide
  by_cases lt : y<pk
  · let o : I := .add 217 254 44
    let st := Physical.instruction o a (by simp [o,Named.Op.lower])
    have hp : 0<a 154 := by rw [pre.2]; omega
    have z := (fr 44 (by decide)).trans zero
    have k := (fr 254 (by decide)).trans peak
    refine ⟨_,boot.seq (Physical.yes hp st),(fr.mono sub).update (by decide : 217∈joinWrites) _,?_,?_⟩
    · simpa [o,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ledger] using pre.1
    · simp [o,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,MV.peak,z,k,max_eq_left lt.le]
  · have off : ¬0<a 154 := by rw [pre.2]; omega
    refine ⟨_,boot.seq (Physical.no off (Physical.skip _)),(fr.mono sub).update (by decide : ctl∈joinWrites) 1,?_,?_⟩
    · simpa [Finsupp.update_apply,ledger,show ctl=256 from rfl] using pre.1
    · simpa [Finsupp.update_apply,MV.peak,show ctl=256 from rfl,max_eq_right (by omega : pk≤y)]
        using (fr 217 (by decide)).trans cash.2

def changeWrites : Finset ℕ := {151,160,162,164,252}
theorem change_path {m d} (B : Mat m d) (s : Run (Change d)) {fp up desc n u}
    (hu : 257<up) (hf : 257<fp) (saved : Saved B s fp up desc n u)
    (dim : u 161=(d : ℤ)) (wC : u 152=(C5.width (applyChange B s.out) : ℤ)) (zero : u 44=0) :
    let v := evalBlock changeOps u
    Physical (block changeOps) u v ∧ SameOutside changeWrites u v ∧ BasisAt (changeGrid s.out) up (2*d) v ∧
      v 252=((C5.width B+C5.width (applyChange B s.out) : ℕ) : ℤ) := by
  intro v
  have fr : SameOutside changeWrites u v := evalBlock_frame (by simp [changeOps,changeWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
  refine ⟨Physical.blockRun _ _ (by simp [changeOps,Named.Op.lower]),fr,
    ⟨?_,(fr _ (by decide)).trans dim,?_,?_,hu,?_⟩,?_⟩
  · change v 160=(d : ℤ)
    simp [v,changeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,zero]
  · change v 164=(up : ℤ)
    simp (disch := omega) [v,changeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      saved.origin,(by omega),saved.changePtr,show fp+1≠252 by omega,show fp+1≠151 by omega]
  · change v 162=((2*d : ℕ) : ℤ)
    simp [v,changeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim]; ring
  · intro i j
    rw [show up+i.val*(2*d)+2*j.val=up+2*(i.val*d+j.val) by ring]
    apply keepPair fr _ _ (SlideWire.toPairs _ _ _ saved.change i j)
    all_goals simp [changeWrites]; omega
  · simp [v,changeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,saved.origin,saved.widthB,wC]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
