import LinftySVP.Layered.Impl.ReduceBasis.SlideDescriptors

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideApply
open Algorithm Structured Kit ArrayKernel C5 MV
open SlideWire (word changeGrid)
open SlideInstall (Data)

def resultData {m d} (B : Mat m d) (U : Change d) : LLL.StateData m d :=
  let a := LLL.initialData B U
  {a with tables := {a.tables with output := fun j r => some (applyChange B U r j)}}

theorem preparedPath {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) :
    let l := LLL.layout p m d hp (fun _ => none)
    Invocation l code (LLL.headers p m d) (LLL.headers p m d)
      (LLL.initialData B U).grid (resultData B U).grid := by
  intro l bg
  exact path (hp := hp) (bg := bg) (LLL.Shape.initial p m d).static (LLL.initialData B U) U
    (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

/-- The two physically copied inputs represent the initial grid. -/
theorem denseSource {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) (u : Memory)
    (pre : SlideDescriptors.Described p m d u ∧ Data (word B) p u ∧ Data (word (changeGrid U)) (LLL.uBase p m d) u) :
    Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.headers p m d) (LLL.initialData B U).grid) u := by
  apply SlideArray.entry (LLL.layout p m d hp (fun _ => none)) _ _ u pre.1
  intro k q hit
  rcases k with (k|k)|k
  · cases k with
    | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact SlideWire.toPairs _ _ _ pre.2.1 i j
    | _ => contradiction
  · cases k <;> simp [LLL.initialData,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
  · cases k with
    | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact SlideWire.toPairs _ _ _ pre.2.2 j i
    | _ => contradiction

/-- Execute on the two physically copied inputs and read every rational pair from
the output plane. The same run returns the enclosing LLL arena to its caller. -/
theorem dense {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) :
    SlideSteps.Fragment code (LLL.owned p m d)
      (fun u => SlideDescriptors.Described p m d u ∧ Data (word B) p u ∧
        Data (word (changeGrid U)) (LLL.uBase p m d) u)
      (Data (word (applyChange B U)) (SizePass.baseR p m d)) := by
  let l := LLL.layout p m d hp (fun _ => none)
  let h := LLL.headers p m d
  let f := preparedPath hp B U
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u pre => ?_⟩
  obtain ⟨v,j,st,bd,fr,out⟩ := returnFrame l (LLL.cover hp _) f w u fit (denseSource hp B U u pre)
  refine ⟨v,j,st,bd,fr,SlideWire.fromPairs _ _ _ ?_⟩
  intro r c
  let key : LLL.Key m d := .inl (.inr (.output r c))
  have pair := l.known h (a := (resultData B U).grid) (k := key) (x := applyChange B U r c) rfl
  have loc : l.addr key=SizePass.baseR p m d+2*(r.val*d+c.val) := by
    simp [l,key,LLL.layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseR,SizePass.baseU]
    ring
  rw [←loc]
  exact ⟨out _ _ pair.1,out _ _ pair.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideApply
