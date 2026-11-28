import LinftySVP.Layered.Impl.ReduceBasis.MVConditionProgram
import LinftySVP.Layered.Impl.ReduceBasis.SlideCount

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionProgram
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def sumWrites : Finset ℕ := {130,150,151,218,251,252,ctl}
structure Directory (p : ℕ) (xs : List ℕ) (u : Memory) : Prop where
  base : u 249=(p : ℤ)
  count : u 250=(xs.length : ℤ)
  cells : ∀ i : Fin xs.length, u (p+5*i.val+4)=(xs[i] : ℤ)

theorem Directory.keep {p xs u v} (h : Directory p xs u) (hi : 257<p) (f : SameOutside sumWrites u v) : Directory p xs v :=
  ⟨(f _ (by decide)).trans h.base,(f _ (by decide)).trans h.count,fun i =>
    (f _ (by simp [sumWrites,show ctl=256 from rfl]; omega)).trans (h.cells i)⟩

private def partialSum (xs : List ℕ) (n k : ℕ) := n+(xs.take k).sum

private theorem sumItem (p base : ℕ) (xs : List ℕ) (hi : 257<p) (i : Fin xs.length) :
    let state := fun k u => Directory p xs u ∧ u 218=(partialSum xs base k : ℤ)
    Paid (block itemOps) sumWrites (fun u => state i.val u ∧ SlideCount.head sumCtr xs.length i.val u)
      (fun v => state (i.val+1) v ∧ v 251=(i.val : ℤ)) 7 := by
  intro state
  apply Paid.block _ (by simp [itemOps,Named.Op.lower])
  have pos : ((p : ℤ)+i.val*5+4).toNat=p+5*i.val+4 := by
    rw [mul_comm (i.val : ℤ)]; omega
  have spare (r : ℕ) (hr : r≤251) : p+5*i.val+4 ≠ r := by omega
  apply Fragment.uniformBlock (det := by simp [itemOps,Named.Op.lower])
  · rintro u v ⟨⟨a,uw⟩,uh⟩ ⟨⟨b,vw⟩,vh⟩
    have ui : u 251=(i.val : ℤ) := uh.1
    have vi : v 251=(i.val : ℤ) := vh.1
    simp (disch := decide) [itemOps,blockBudget,atomBudget,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,a.base,b.base,ui,vi,uw,vw,pos,spare,a.cells i,b.cells i]
  · rintro u ⟨⟨hd,acc⟩,head⟩
    let S : Finset ℕ := {150,151,218}
    have fr : SameOutside S u (evalBlock itemOps u) := evalBlock_frame (by
      simp [S,itemOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have f := fr.mono (by decide : S⊆sumWrites)
    have ix : u 251=(i.val : ℤ) := head.1
    refine ⟨f,⟨hd.keep hi f,?_⟩,(fr _ (by decide)).trans ix⟩
    have ps : partialSum xs base (i.val+1)=partialSum xs base i.val+xs[i] := by
      unfold partialSum
      rw [List.take_succ_eq_append_getElem i.isLt]
      simp [Nat.add_assoc]
    rw [ps,Nat.cast_add]
    simp (disch := decide) [itemOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,hd.base,pos,spare,
      hd.cells i,acc]

theorem sumHistory (p base : ℕ) (xs : List ℕ) (hi : 257<p) :
    Paid workCode sumWrites (fun u => Directory p xs u ∧ u 216=(base : ℤ))
      (fun v => v 218=((base+xs.sum : ℕ) : ℤ)) (7+13*xs.length) := by
  let state (k : ℕ) (u : Memory) := Directory p xs u ∧ u 218=(partialSum xs base k : ℤ)
  have init : Fragment (block [.const 150 0,.add 218 216 150]) sumWrites
      (fun u => Directory p xs u ∧ u 216=(base : ℤ)) (state 0) := by
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro u v a b
      simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,a.2,b.2]
    · intro u pre
      have fr : SameOutside sumWrites u (evalBlock [.const 150 0,.add 218 216 150] u) :=
        evalBlock_frame (by simp [sumWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
      exact ⟨fr,pre.1.keep hi fr,by simp [partialSum,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pre.2]⟩
  have inside : SlideCount.scratch sumCtr⊆sumWrites := by decide
  have loop := SlideCount.paid sumCtr xs.length 7 sumWrites (block itemOps) state inside
    (fun _ _ h => h.1.count) (by
      intro k u v fr h
      exact ⟨h.1.keep hi (fr.mono inside),(fr 218 (by decide)).trans h.2⟩) (fun i => sumItem p base xs hi i)
  apply ((Paid.block init (by simp [Named.Op.lower])).seq loop).widen (fun _ => id) _ (by simp; omega)
  intro v out; simpa only [partialSum,List.take_length] using out.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionProgram
