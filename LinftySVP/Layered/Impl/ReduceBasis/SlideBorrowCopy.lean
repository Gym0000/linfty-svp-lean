import LinftySVP.Layered.Impl.ReduceBasis.SlideMeasuredTimes
import LinftySVP.Layered.Impl.ReduceBasis.SlideDurableQuery

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private def copyWrites (dst d : ℕ) := {48,118,ctl} ∪ Finset.Ico dst (dst+d)
private def copyCell := Named.Stmt.seq (getZ 118 146 116) (setZ 170 116 118)

private theorem oneRead (src j : ℕ) (x : ℤ) (whereSrc : src=0 ∨ 257<src) (null : src=0 → x=0) :
    SlideSteps.Fragment (getZ 118 146 116) {48,118,ctl}
      (fun u => u 146=(src : ℤ) ∧ u 116=(j : ℤ) ∧ (src≠0 → u (src+j)=x)) (fun v => v 118=x) := by
  rcases whereSrc with rfl|hi
  · have val := null rfl
    apply Fragment.no (x := 0) (by decide) (fun _ h => h.1) (by simp)
      (fun u h => by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h)
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intros; rfl
    · intro u h
      exact ⟨by simpa [Named.Op.lower,bank,Op.eval] using ((SameOutside.update_singleton u 118 0).mono (by decide : ({118}:Finset ℕ)⊆{48,118,ctl})),by simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,val]⟩
  · have loc : ((src : ℤ)+j).toNat=src+j := by omega
    have ne : src+j≠48 := by omega
    apply Fragment.yes (x := (src : ℤ)) (by omega) (fun _ h => h.1)
    apply Fragment.uniformBlock (os := [.add 48 146 116,.load 118 48]) (det := by simp [Named.Op.lower])
    · intro u v h g
      simp [blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
        Finsupp.update_apply,h.1,g.1,h.2.1,g.2.1,loc,ne,h.2.2 (by omega),g.2.2 (by omega)]
    · intro u h
      exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),
        by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,loc,ne,h.2.2 (by omega)]⟩

private theorem oneStore (dst j : ℕ) (x : ℤ) :
    SlideSteps.Fragment (setZ 170 116 118) {48,dst+j}
      (fun u => u 170=(dst : ℤ) ∧ u 116=(j : ℤ) ∧ u 118=x) (fun v => v (dst+j)=x) := by
  have loc : ((dst : ℤ)+j).toNat=dst+j := by omega
  apply Fragment.uniformBlock (os := [.add 48 170 116,.store 48 118]) (det := by simp [Named.Op.lower])
  · intro u v h g; simp [blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
      Finsupp.update_apply,h.1,g.1,h.2.1,g.2.1,h.2.2,g.2.2,loc]
  · intro u h
    exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,h.2.1,loc]),
      by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2,loc]⟩

def CopyInput {d} (z : Coeff d) (src dst : ℕ) (u : Memory) :=
  u 146=(src : ℤ) ∧ u 170=(dst : ℤ) ∧ CoeffAt u src z

theorem borrowedCopy {d} (z : Coeff d) (src dst : ℕ) (hd : 257<dst) (sep : src=0 ∨ dst+d ≤ src) :
    Paid (copyZ 170 146) (MV.cursors 116 117 ∪ copyWrites dst d)
      (fun u => CopyInput z src dst u ∧ u 161=(d : ℤ) ∧ u 44=0 ∧ u 45=1)
      (SlideInstall.Data z dst) (SlideMeasure.cost d 6) := by
  let W := copyWrites dst d
  let I (j : ℕ) (u : Memory) := CopyInput z src dst u ∧ ∀ i : Fin d, i.val<j → u (dst+i.val)=z i
  have keep {u v : Memory} {E : Finset ℕ} (fr : SameOutside E u v)
      (s : 146∉E) (t : 170∉E) (miss : ∀ i : Fin d, src≠0 → src+i.val∉E)
      (h : CopyInput z src dst u) : CopyInput z src dst v := by
    refine ⟨(fr _ s).trans h.1,(fr _ t).trans h.2.1,?_⟩
    rcases h.2.2 with f|⟨p,rd⟩
    · exact Or.inl f
    · exact Or.inr ⟨p,fun i => (fr _ (miss i (by omega))).trans (rd i)⟩
  have go := SlideMeasure.timesPaid 116 117 rank copyCell d 6 I W (by decide) (by decide) (by decide) (by decide)
    (by simp [W,copyWrites,show ctl=256 from rfl]; omega) (by simp [W,copyWrites,show ctl=256 from rfl]; omega)
    (by simp [W,copyWrites,show ctl=256 from rfl]; omega) (by
      intro j u v fr h
      refine ⟨keep fr (by decide) (by decide) (fun i nz => ?_) h.1,fun i lt => (fr _ ?_).trans (h.2 i lt)⟩
      · rcases sep with zero|lo; exact (nz zero).elim; simp [MV.cursors,show ctl=256 from rfl]; omega
      · simp [MV.cursors,show ctl=256 from rfl]; omega) (by
      intro j
      let E : Finset ℕ := {48,118,ctl,dst+j.val}
      let P (u : Memory) := I j.val u ∧ u 116=(j.val : ℤ) ∧ u 117=((d-j.val : ℕ) : ℤ) ∧ u 45=1
      have sub : E⊆W := by intro i hi; simp [E,W,copyWrites] at *; omega
      by_cases any : ∃ u, P u
      · obtain ⟨u,initial⟩ := any
        have srcShape : src=0 ∨ 257<src := by rcases sep with h|h <;> omega
        have null : src=0 → z j=0 := by
          intro zero
          rcases initial.1.1.2.2 with ⟨_,eq⟩|⟨lo,_⟩
          · rw [eq]; rfl
          · omega
        have f := (oneRead src j.val (z j) srcShape null).weaken (P' := P) (fun v h =>
          ⟨h.1.1.1,h.2.1,fun nz => by rcases h.1.1.2.2 with ⟨z,_⟩|⟨_,rd⟩; exact (nz z).elim; exact rd j⟩) (fun _ x => x)
        have first := SlideCount.retain (S := fun v => v 170=(dst : ℤ) ∧ v 116=(j.val : ℤ) ∧ v 118=z j) f (show ({48,118,ctl}:Finset ℕ)⊆E by intro i h; simp [E] at *; tauto)
          (fun _ _ h fr x => And.intro ((fr 170 (by decide)).trans h.1.1.2.1)
            ⟨(fr 116 (by decide)).trans h.2.1,x⟩)
        have last := SlideCount.retain (oneStore dst j.val (z j)) (show ({48,dst+j.val}:Finset ℕ)⊆E by intro i h; simp [E] at *; tauto)
          (fun _ _ _ _ x => x)
        have path := first.seq last
        apply SlideInstall.keepPaid (SlideStraightCost.paid path (show SlideStraightCost.price copyCell=some 6 from rfl)) sub
          (fun _ h => h)
        intro a b h fr result
        refine ⟨keep fr (by simp [E,show ctl=256 from rfl]; omega) (by simp [E,show ctl=256 from rfl]; omega)
          (fun i nz => by have lo := sep.resolve_left nz; have ix := j.isLt; simp [E,show ctl=256 from rfl]; omega) h.1.1,?_⟩
        intro i lt
        by_cases eq : i=j
        · exact eq ▸ result
        · have diff : i.val≠j.val := fun e => eq (Fin.ext e)
          exact (fr _ (by simp [E,show ctl=256 from rfl,diff]; omega)).trans (h.1.2 _ (by omega))
      · exact ⟨⟨0,0,0⟩,fun _ _ m hm => (any ⟨m,hm⟩).elim⟩)
  exact go.widen (fun _ h => ⟨⟨h.1,by simp⟩,h.2⟩) (fun _ h i => h.2 i i.isLt) le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
