import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumExecute

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem Runs.branch {r : R} {yes no : Text} {P : Memory → Prop} {z : ℤ}
    (word : ∀ u, P u → u r.val=z) (on : 0<z → Runs yes P) (off : ¬0<z → Runs no P) :
    Runs (.ifPos r yes no) P := by
  apply Runs.family
  intro a h
  by_cases pos : 0<z
  · obtain ⟨b,f⟩ := (on pos).use a h
    exact ⟨_,Path.yes (fun j => word _ (h j)) pos f⟩
  · obtain ⟨b,f⟩ := (off pos).use a h
    exact ⟨_,Path.no (fun j => word _ (h j)) pos f⟩

theorem Runs.qlt {yes no : Text} {P : Memory → Prop} (a b : R) (x y : ℚ)
    (aa : (a+1).val=a.val+1) (bb : (b+1).val=b.val+1) (ah : 49<a.val) (bh : 49<b.val)
    (left : ∀ u, P u → Rational.Pair u a.val x) (right : ∀ u, P u → Rational.Pair u b.val y)
    (stable : ∀ u v, P u → SameOutside {47,48,49} u v → P v)
    (Y : x<y → Runs yes P) (N : ¬x<y → Runs no P) : Runs (MV.qlt a b yes no) P := by
  let os : Ops := [.mul addr a (b+1),.mul aux b (a+1),.sub flag aux addr]
  let z := y.num*(x.den : ℤ)-x.num*(y.den : ℤ)
  have eq : 0<z ↔ x<y := by rw [Rat.lt_iff]; dsimp [z]; omega
  apply Runs.family
  intro u pre
  let v j := evalBlock os (u j)
  have first : Path (block os) u v := by
    apply Path.block (det := by simp [os,Named.Op.lower])
    intro i j
    simp (disch := omega) [os,addr,aux,flag,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,aa,bb,(left _ (pre i)).num,(left _ (pre i)).den,
      (right _ (pre i)).num,(right _ (pre i)).den,(left _ (pre j)).num,(left _ (pre j)).den,
      (right _ (pre j)).num,(right _ (pre j)).den]
  have fr j : SameOutside {47,48,49} (u j) (v j) := evalBlock_frame
    (by simp [os,addr,aux,flag,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have tag j : v j flag.val=z := by
    simp (disch := omega) [v,os,z,addr,aux,flag,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      aa,bb,(left _ (pre j)).num,(left _ (pre j)).den,(right _ (pre j)).num,(right _ (pre j)).den]
    split_ifs <;> omega
  have pv j := stable _ _ (pre j) (fr j)
  by_cases active : x<y
  · obtain ⟨c,run⟩ := (Y active).use v pv
    exact ⟨_,first.seq (Path.yes tag (eq.mpr active) run)⟩
  · obtain ⟨c,run⟩ := (N active).use v pv
    exact ⟨_,first.seq (Path.no tag (fun h => active (eq.mp h)) run)⟩

theorem constRuns (r : R) (z : ℤ) (P : Memory → Prop) : Runs (op (.const r z)) P :=
  Runs.fromFragment (SlideSwitch.literal {r.val} r z (by simp) P)

theorem skipRuns (P : Memory → Prop) : Runs (.skip : Text) P := Runs.fromFragment (SlideSwitch.skip ∅ P)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
