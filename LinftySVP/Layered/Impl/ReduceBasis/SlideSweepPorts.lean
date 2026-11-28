import LinftySVP.Layered.Impl.ReduceBasis.SlideStraight

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweep
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def controls : Finset ℕ := {6,7,9,140,141,ctl}
structure View (d : ℕ) where
  area : Finset ℕ
  within : controls ⊆ area
  payload : Change d → Ledger → Memory → Prop
  stable : ∀ {U s m v}, SameOutside controls m v → payload U s m → payload U s v

def base {d} (v : View d) (k : ℕ) (U : Change d) (s : Ledger) (u : Memory) :=
  v.payload U s u ∧ u 4=(d : ℤ) ∧ u 5=(k : ℤ)
def startAt {d} (v : View d) (k : ℕ) (U : Change d) (s : Ledger) (i : ℕ) (u : Memory) :=
  base v k U s u ∧ u 6=(i : ℤ)
def args {d} (v : View d) (k : ℕ) (U : Change d) (s : Ledger) (i l : ℕ) (u : Memory) :=
  startAt v k U s i u ∧ u 7=(l : ℤ) ∧ u 9=0
def returned {d} (v : View d) (k : ℕ) (U : Change d) (s : Ledger) (i l : ℕ) (u : Memory) :=
  startAt v k U s i u ∧ u 7=(l : ℤ)
def cursor {d} (v : View d) (k : ℕ) (U : Change d) (s : Ledger) (i : ℕ) (test : ℤ) (u : Memory) :=
  startAt v k U s i u ∧ u 140=test

theorem baseKeep {d k U s m u} (v : View d) (fr : SameOutside controls m u) (h : base v k U s m) :
    base v k U s u := ⟨v.stable fr h.1,(fr 4 (by decide)).trans h.2.1,(fr 5 (by decide)).trans h.2.2⟩

theorem guardReset {d k U s i z m} (v : View d) (h : cursor v k U s i z m) :
    cursor v k U s i z (m.update ctl 1) := by
  refine ⟨⟨baseKeep v ((SameOutside.refl controls m).update (by simp [controls]) 1) h.1.1,?_⟩,?_⟩
  · simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.1.2
  · simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.2

def reset : Text := block [.const 6 0]
def lengthOps (r : Fin 256) : Ops := [.sub 7 4 r,.const 9 0]
def clamp : Text := .ifPos 7 .skip (block [.const 7 0])
def prepare (r : Fin 256) : Text := .seq (block (lengthOps r)) clamp
def beginOps : Ops := [.const 141 0,.add 6 7 141,.const 140 1]
def tickOps : Ops := [.const 141 1,.add 6 6 141,.sub 140 5 6]

theorem resetPath {d k U s} (v : View d) :
    SlideSteps.Fragment reset v.area (base v k U s) (startAt v k U s 0) := by
  apply Fragment.uniformBlock (os := [.const 6 0]) (det := by simp [Named.Op.lower])
  · intros; rfl
  · intro m h
    have f : SameOutside controls m (evalBlock [.const 6 0] m) := by
      apply evalBlock_frame; simp [writesIn,controls,Named.Op.lower,bank,Op.writeAddress]
    exact ⟨f.mono v.within,baseKeep v f h,by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]⟩

theorem preparePath {d k U s i} (v : View d) (r : Fin 256) (j : ℕ)
    (read : ∀ m, startAt v k U s i m → m r.val=(j : ℤ)) :
    SlideSteps.Fragment (prepare r) v.area (startAt v k U s i) (args v k U s i (d-j)) := by
  let P (m : Memory) := startAt v k U s i m ∧ m 7=(d : ℤ)-j ∧ m 9=0
  let Q := args v k U s i (d-j)
  have first : SlideSteps.Fragment (block (lengthOps r)) v.area (startAt v k U s i) P := by
    apply Fragment.uniformBlock (det := by simp [lengthOps,Named.Op.lower])
    · intro m u h g
      simp [lengthOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,
        h.1.2.1,g.1.2.1,read m h,read u g]
    · intro m h
      have f : SameOutside ({7,9} : Finset ℕ) m (evalBlock (lengthOps r) m) := by
        apply evalBlock_frame; simp [lengthOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
      have fr := f.mono (show ({7,9} : Finset ℕ)⊆controls by decide)
      refine ⟨fr.mono v.within,⟨baseKeep v fr h.1,(f 6 (by decide)).trans h.2⟩,?_,?_⟩
      all_goals simp [lengthOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.2.1,read m h]
  apply first.seq
  by_cases le : j<d
  · apply Fragment.yes (x := (d : ℤ)-j) (by omega) (fun _ h => h.2.1)
    refine ⟨⟨0,0,0⟩,fun w _ m h => ⟨m,0,Steps.skip _ _,le_rfl,SameOutside.refl _ _,h.1,?_,h.2.2⟩⟩
    rw [h.2.1]; omega
  · have zero : d-j=0 := by omega
    have tag : ∀ m, Q m → Q (m.update ctl 1) := by
      rintro m ⟨⟨base,ix⟩,len,flag⟩
      refine ⟨⟨baseKeep v ((SameOutside.refl controls m).update (by simp [controls]) 1) base,?_⟩,?_,?_⟩
      all_goals simpa [Finsupp.update_apply,show ctl=256 from rfl] using (by assumption : _)
    apply Fragment.no (x := (d : ℤ)-j) (by omega) (fun _ h => h.2.1) (v.within (by simp [controls])) tag
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intros; rfl
    · intro m h
      have f : SameOutside ({7} : Finset ℕ) m (evalBlock [.const 7 0] m) := by
        apply evalBlock_frame; simp [writesIn,Named.Op.lower,bank,Op.writeAddress]
      have fr := f.mono (show ({7} : Finset ℕ)⊆controls by decide)
      exact ⟨fr.mono v.within,⟨baseKeep v fr h.1.1,(f 6 (by decide)).trans h.1.2⟩,
        by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero],(f 9 (by decide)).trans h.2.2⟩

theorem beginPath {d k U s i l} (v : View d) :
    SlideSteps.Fragment (block beginOps) v.area (returned v k U s i l) (cursor v k U s l 1) := by
  apply Fragment.uniformBlock (det := by simp [beginOps,Named.Op.lower])
  · intro m u h g
    simp [beginOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,h.2,g.2]
  · intro m h
    have fr : SameOutside controls m (evalBlock beginOps m) := by
      apply evalBlock_frame; simp [beginOps,controls,writesIn,Named.Op.lower,bank,Op.writeAddress]
    refine ⟨fr.mono v.within,⟨baseKeep v fr h.1.1,?_⟩,?_⟩
    all_goals simp [beginOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.2]

theorem tickPath {d k U s i l} (v : View d) :
    SlideSteps.Fragment (block tickOps) v.area (returned v k U s i l) (cursor v k U s (i+1) ((k : ℤ)-(i+1))) := by
  apply Fragment.uniformBlock (det := by simp [tickOps,Named.Op.lower])
  · intro m u h g
    simp [tickOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,h.1.2,g.1.2,h.1.1.2.2,g.1.1.2.2]
  · intro m h
    have fr : SameOutside controls m (evalBlock tickOps m) := by
      apply evalBlock_frame; simp [tickOps,controls,writesIn,Named.Op.lower,bank,Op.writeAddress]
    refine ⟨fr.mono v.within,⟨baseKeep v fr h.1.1,?_⟩,?_⟩
    all_goals simp [tickOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.2,h.1.1.2.2]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweep
