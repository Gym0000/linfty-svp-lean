import LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlideChargeMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (facts)
open private copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

def Borrowed {m d} (B : Mat m d) (z : Coeff d) (rp dst p src ops pk : ℕ) (u : Memory) :=
  Params u rp dst p m d ∧ SlideArray.Basis u p B ∧ u 146=(src : ℤ) ∧ CoeffAt u src z ∧
    u 218=(ops : ℤ) ∧ u 217=(pk : ℤ)

theorem copyFixed {m d} (B : Mat m d) (z : Coeff d) (rp dst p src ops pk : ℕ) (r : Room rp dst p d)
    (above : src=0 ∨ p+2*m*d ≤ src) : Paid copyCode (bankCells ∪ words dst d)
      (Borrowed B z rp dst p src ops pk) (Ready B z rp dst p ops pk) (9+SlideMeasure.cost d 6) := by
  have rh := r.above; have gap := r.desc; have endZ := r.output
  let P := Borrowed B z rp dst p src ops pk
  let E := bankCells ∪ words dst d
  let Q (u : Memory) := CopyInput z src dst u ∧ u 161=(d : ℤ) ∧ u 44=0 ∧ u 45=1
  have init : SlideSteps.Fragment (Layered.block setupOps) E P Q := by
    apply Fragment.uniformBlock (det := by simp [setupOps,Named.Op.lower])
    · intro u v h g
      simp [setupOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
        Finsupp.update_apply,h.1.rows,g.1.rows,h.1.rank,g.1.rank,h.1.src,g.1.src,h.1.answer,g.1.answer]
    · intro u h
      have fr : SameOutside setupCells u (evalBlock setupOps u) := evalBlock_frame (by
        simp [setupOps,setupCells,writesIn,Named.Op.lower,bank,Op.writeAddress])
      have fixed : CoeffAt (evalBlock setupOps u) src z := by
        rcases h.2.2.2.1 with null|⟨hi,rd⟩
        · exact Or.inl null
        · exact Or.inr ⟨hi,fun i => (fr _ (by simp [setupCells]; omega)).trans (rd i)⟩
      refine ⟨fr.mono ((by decide : setupCells⊆bankCells).trans Finset.subset_union_left),
        ⟨(fr 146 (by decide)).trans h.2.2.1,?_,fixed⟩,?_,?_,?_⟩
      all_goals simp [setupOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.rank,h.1.answer]
  have raw := borrowedCopy z src dst (by omega) (above.imp_right fun lo => by omega)
  have copy := SlideInstall.keepPaid raw (E := E) (by
    intro i hi; simp [E,MV.cursors,copyWrites,bankCells,words,show ctl=256 from rfl] at *; omega)
    (fun _ h => h) (fun _ _ _ _ x => x)
  obtain ⟨b,go⟩ := (Paid.block init (by simp [setupOps,Named.Op.lower])).seq copy
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,j,st,le,_,_⟩ := go w fit u h
  obtain ⟨v',actual,fr,out⟩ := copied B z rp dst p src ops pk u r h.1 h.2.1 h.2.2.1 h.2.2.2.1 above h.2.2.2.2.1 h.2.2.2.2.2
  have eq := actual.memory st
  exact ⟨v,j,st,le,eq ▸ fr,eq ▸ out⟩

/-- A borrowed address may depend on the oracle's physical return. Joining
all addresses in its declared finite area fixes the budget before the call. -/
theorem finitePaid {ι : Type} [Fintype ι] {t D Q n} {P : ι → Memory → Prop} (family : ∀ i : ι, Paid t D (P i) Q n) :
    Paid t D (fun u => ∃ i, P i u) Q n := by
  classical
  let b (i : ι) := Classical.choose (family i)
  let bound : Budget := ⟨n,Finset.univ.sup fun i => (b i).top,Finset.univ.sup fun i => (b i).width⟩
  refine ⟨bound,fun w fit u ⟨i,h⟩ => (Classical.choose_spec (family i)) w ?_ u h⟩
  exact ⟨(Finset.le_sup (f := fun i => (b i).top) (Finset.mem_univ i)).trans fit.1,
    (Finset.le_sup (f := fun i => (b i).width) (Finset.mem_univ i)).trans fit.2⟩

def Pick (H p m d : ℕ) := {i : Fin (H+1) // i.val=0 ∨ p+2*m*d ≤ i.val}
instance (H p m d : ℕ) : Fintype (Pick H p m d) := inferInstanceAs (Fintype {i : Fin (H+1) // _})


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
