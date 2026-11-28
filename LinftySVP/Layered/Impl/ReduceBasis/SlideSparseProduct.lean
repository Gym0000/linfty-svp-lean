import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideProduct
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideWire (word changeGrid)
open FasterSVP.GDD26 (intMatrixRat)

def inputs {d} (U R : Change d) : Grid (LLL.Key d d)
  | .inr (.current i j) => some (U i j : ℚ)
  | .inl (.inr (.change i j)) => some (R i j : ℚ)
  | _ => none

noncomputable def output {d} (U R : Change d) :=
  (LLL.vPlane d d).paint (inputs U R) (fun i j => (combine U R i j : ℚ)) (d*d)

/-- This multiply reads only the two change planes. The numerical basis at the
arena base can still contain arbitrary words from a differently shaped child. -/
theorem path {d p} (U R : Change d) (hp : 257<p) :
    let l := LLL.layout p d d hp (fun _ => none)
    let h := LLL.headers p d d
    Invocation l LLL.multiply h h (inputs U R) (output U R) := by
  intro l h bg
  let e := LLL.layout p d d hp bg
  let plane := LLL.vPlane d d
  let f := fun i j => (combine U R i j : ℚ)
  let st := (LLL.Shape.initial p d d).static
  apply plane.tabulate e h Gram.cols SizePass.rankRows (inputs U R) f LLL.multiplyEntry st.rank ⟨rfl,rfl⟩
  · intro j; exact ⟨rfl,rfl,rfl⟩
  intro j i g
  let sh := (st.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
  let hh := SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val
  have ri : hh 20=some (i.val : ℤ) := rfl
  have cj : hh 16=some (j.val : ℤ) := rfl
  have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
    rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (R k j : ℚ) := by
    rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  let call := dotPath (l := e) (a := g) 1 sh.rank (sh.uView ri) (sh.rView cj) (sh.vAt ri cj)
    (fun k => (U i k : ℚ)) (fun k => (R k j : ℚ)) left right
  have val : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (R k j : ℚ))=f i j := by
    simp [f,combine,Matrix.mul_apply,dotProduct]
  exact ⟨val ▸ call⟩

/-- The two wire-format operands represent the input grid of the multiplication. -/
theorem denseSource {p d} (U R : Change d) (hp : 257<p) (u : Memory)
    (pre : SlideDescriptors.Described p d d u ∧ SlideInstall.Data (word (changeGrid U)) (LLL.uBase p d d) u ∧
      SlideInstall.Data (word (intMatrixRat R)) (SizePass.baseU p d d) u) :
    Represents ((LLL.layout p d d hp (fun _ => none)).store (LLL.headers p d d) (inputs U R)) u := by
  let l := LLL.layout p d d hp (fun _ => none)
  have uData := SlideWire.toPairs _ _ _ pre.2.1
  apply SlideArray.entry l _ _ u pre.1
  rintro ((g|s)|a) q hit
  · contradiction
  · cases s with
    | change i j =>
      obtain rfl : (R i j : ℚ)=q := Option.some.inj hit
      have addr : l.addr (.inl (.inr (.change i j)))=SizePass.baseU p d d+2*(i.val*d+j.val) := by
        simp [l,LLL.layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseU]; ring
      rw [addr]; exact (SlideWire.toPairs _ _ _ pre.2.2) i j
    | _ => contradiction
  · cases a with
    | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact uData j i
    | _ => contradiction

theorem dense {p d} (U R : Change d) (hp : 257<p) :
    SlideSteps.Fragment LLL.multiply (LLL.owned p d d)
      (fun u => SlideDescriptors.Described p d d u ∧
        SlideInstall.Data (word (changeGrid U)) (LLL.uBase p d d) u ∧
        SlideInstall.Data (word (intMatrixRat R)) (SizePass.baseU p d d) u)
      (SlideInstall.Data (word (changeGrid (combine U R))) (LLL.vBase p d d)) := by
  let l := LLL.layout p d d hp (fun _ => none)
  let h := LLL.headers p d d
  let f := path U R hp
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u pre => ?_⟩
  obtain ⟨v,j,st,bd,fr,ret⟩ := returnFrame l (LLL.cover hp _) f w u fit (denseSource U R hp u pre)
  refine ⟨v,j,st,bd,fr,SlideWire.fromPairs _ _ _ ?_⟩
  intro r c
  have val : output U R (.inr (.next c r))=some (combine U R c r : ℚ) :=
    ((LLL.vPlane d d).atKey _ _ (d*d) c r).trans (ite_eq_left (ordinal_lt ..))
  have pair := l.known h val
  have addr : l.addr (.inr (.next c r))=LLL.vBase p d d+2*(r.val*d+c.val) := by
    simp [l,LLL.layout,Layout.banks,LLL.auxLayout,LLL.auxIndex,LLL.vBase]; ring
  rw [←addr]
  exact ⟨ret _ _ pair.1,ret _ _ pair.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideProduct
