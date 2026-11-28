import LinftySVP.Layered.Impl.ReduceBasis.SlideFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
open Algorithm Structured Kit ArrayKernel SlideSteps MV

inductive Bin | add | mul | twiceMul | sub
def Bin.value : Bin → ℤ → ℤ → ℤ
  | .add,x,y => x+y | .mul,x,y => x*y | .twiceMul,x,y => x*y+x*y | .sub,x,y => x-y
def Bin.code : Bin → Text
  | .add => op (.add 152 152 153)
  | .mul => op (.mul 152 152 153)
  | .twiceMul => block [.mul 152 152 153,.add 152 152 152]
  | .sub => op (.sub 152 152 153)

private theorem widenArea {fp t P Q} (f : SlideSteps.Fragment t regs P Q) : SlideSteps.Fragment t (area fp) P Q :=
  SlideCount.retain f Finset.subset_union_left (fun _ _ _ _ h => h)

private theorem calculated {fp h} (k : Bin) (x y : ℤ) :
    SlideSteps.Fragment k.code (area fp) (fun m => At fp h m ∧ m 152=x ∧ m 153=y)
      (fun m => At fp h m ∧ m 152=k.value x y) := by
  let P (m : Memory) := At fp h m ∧ m 152=x ∧ m 153=y
  suffices small : SlideSteps.Fragment k.code ({152} : Finset ℕ) P (fun m => m 152=k.value x y) by
    have sub : ({152} : Finset ℕ)⊆regs := by decide
    exact SlideCount.retain small (sub.trans Finset.subset_union_left) (fun _ _ h fr out => ⟨h.1.keep (fr.mono sub),out⟩)
  cases k with
  | twiceMul =>
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro m v h g
      simp [blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,operands,memoryAddresses,
        Finsupp.update_apply,h.2.1,h.2.2,g.2.1,g.2.2]
    · intro m h
      exact ⟨evalBlock_frame (by simp [writesIn,Op.writeAddress,Named.Op.lower,bank]),
        by simp [Bin.value,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.2.1,h.2.2]⟩
  | _ =>
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intro m v h g
      simp [atomBudget,Op.instruction,Named.Op.lower,bank,operands,memoryAddresses,h.2.1,h.2.2,g.2.1,g.2.2]
    · intro m h
      refine ⟨?_,by simp [Bin.value,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.2.1,h.2.2]⟩
      simp only [Named.Op.lower,bank,Op.eval]
      exact (SameOutside.refl _ m).update (by decide) _

private theorem selectNat {fp h} (x y : ℕ) :
    SlideSteps.Fragment (.ifPos 152 .skip (op (.const 152 0))) (area fp)
      (fun u => At fp h u ∧ u 152=(x : ℤ)-y) (fun u => At fp h u ∧ u 152=((x-y : ℕ) : ℤ)) := by
  by_cases gt : y<x
  · apply Fragment.yes (x := (x : ℤ)-y) (by omega) (fun _ h => h.2)
    apply (SlideSwitch.skip _ _).weaken (fun _ h => h)
    intro u h; exact ⟨h.1,by rw [h.2]; omega⟩
  · apply Fragment.no (x := (x : ℤ)-y) (by omega) (fun _ h => h.2)
      (Finset.mem_union_left _ (by simp [regs])) (by intro u h; exact ⟨h.1.control,by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.2⟩)
    let S : Finset ℕ := {152}
    have sub : S⊆regs := by decide
    apply SlideCount.retain (SlideSwitch.literal S 152 0 (by decide) _) (sub.trans Finset.subset_union_left)
    intro u v h fr val
    change v 152=0 at val
    exact ⟨h.1.keep (fr.mono sub),by rw [val]; omega⟩

theorem bin {fp h} (op : Bin) (dst i j : ℕ) (x y : ℕ) (hp : 257<fp) (rd : h i=some (x : ℤ))
    (rs : h j=some (y : ℤ)) (room : dst<SlideCalls.frameWords) :
    let code := match op with
      | .add => SlideWorkspace.addSlot | .mul => SlideWorkspace.mulSlot
      | .twiceMul => SlideWorkspace.twoWords | .sub => SlideWorkspace.subNat
    let v : ℕ := match op with
      | .add => x+y | .mul => x*y | .twiceMul => 2*(x*y) | .sub => x-y
    SlideSteps.Fragment (code dst i j) (area fp) (At fp h) (At fp (Put h dst (v : ℤ))) := by
  intro code v
  have first := widenArea (fp := fp) (get 152 (by decide) (by decide) hp rd)
  have second := loadKeep 153 (by decide) (by decide) hp rs (fun m => m 152=(x : ℤ))
    (fun fr a => (fr 152 (by decide)).trans a)
  have mid := calculated (h := h) (fp := fp) op (x : ℤ) (y : ℤ)
  have store (n : ℤ) := (put (h := h) (fp := fp) (i := dst) (z := n) 152 (by decide) room).seq
    (SlideSwitch.skip _ _)
  cases op with
  | sub => exact first.seq (second.seq (mid.seq ((selectNat x y).seq (store _))))
  | _ =>
    apply first.seq
    apply second.seq
    apply mid.seq
    apply (store _).weaken (fun _ h => h)
    all_goals simp [v,Bin.value,two_mul]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrame
