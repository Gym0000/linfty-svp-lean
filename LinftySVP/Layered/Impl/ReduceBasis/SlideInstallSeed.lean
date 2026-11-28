import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPrefix
import LinftySVP.Layered.Impl.ReduceBasis.SlidePort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (Words facts)
open SlideFrame (Action At)

def initialFields (m d zp top : ℕ) : Store :=
  Put (Put (Put (Put (fun _ => none) 0 m) 1 d) 4 zp) 11 top

private theorem evalLocal (a : Action) (h : Store) (valid : a.ready h) (closed : Local h) : Local (a.eval h) := by
  have add {h : Store} (closed : Local h) {i : ℕ} {z : ℤ} (lo : i < SlideCalls.frameWords) : Local (Put h i z) := by
    intro j x hj; by_cases eq : j=i
    · exact eq ▸ lo
    · exact closed _ _ (by simpa [Put,eq] using hj)
  induction a generalizing h with
  | skip => exact closed
  | literal _ _ => exact add closed valid
  | copy _ _ | binary _ _ _ _ => exact add closed valid.1
  | seq a b ia ib => exact ib _ valid.2 (ia _ valid.1 closed)

theorem initialLocal (m d zp top : ℕ) : Local (initialFields m d zp top) := by
  intro i z h
  by_contra bad
  have lo : SlideCalls.frameWords ≤ i := by omega
  change 96 ≤ i at lo
  have ne (j : ℕ) (hj : j < 96) : i≠j := by omega
  simp [initialFields,Put,ne] at h

theorem fromSeed {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257 < fp) (u : Memory)
    (rep : Represents (facts (SlidePort.seed fp a .install)) u) :
    let zp := SlidePort.coeffBase fp m d
    let top := SlidePort.scratchBase fp a .install
    At fp (initialFields m d zp top) u ∧ Data a.coeff zp u := by
  intro zp top
  let bank := putAt (∅ : Words) 3 [fp]
  let vals : List ℤ := [m,d,SlidePort.basisBase fp,SlidePort.changeBase fp m d,zp,a.k,a.start,a.len,
    if a.dual then 1 else 0,a.fuel,SlidePort.outputBase fp m d,top]
  let hd := putAt bank fp vals
  let log := putAt hd (fp+14) [SlidePort.descBase fp m d,SlidePort.dataBase fp a .install,0]
  let src := putAt log (SlidePort.basisBase fp) (basisData a.basis)
  have read : ∀ i z, (putAt src zp (zs a.coeff))[i]?=some z → u i=z := rep
  have above : fp+96 ≤ zp := by dsimp [zp,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords]; omega
  have head {i z} (lo : i < fp+12) (h : hd[i]?=some z) : u i=z := by
    apply read
    rw [Plane.put_before _ _ _ (by omega),show src[i]?=log[i]? from Plane.put_before _ _ _ (by dsimp [SlidePort.basisBase,SlideCalls.frameWords]; omega),
      show log[i]?=hd[i]? from Plane.put_before _ _ _ (by omega)]
    exact h
  have cell (i : ℕ) (lt : i < 12) : u (fp+i)=vals[i]'(by simpa [vals] using lt) :=
    head (by omega) (Plane.put_inside bank fp vals (by simpa [vals] using lt))
  refine ⟨⟨head (by omega) (by rw [show hd[3]?=bank[3]? from Plane.put_before _ _ _ (by omega)]; exact Plane.put_inside _ 3 [fp] (k := 0) (by simp)),hp,?_⟩,?_⟩
  · intro i z hz
    by_cases e : i=11
    · subst i; exact (cell 11 (by decide)).trans (by simpa [vals,initialFields,Put] using hz)
    by_cases f : i=4
    · subst i; exact (cell 4 (by decide)).trans (by simpa [vals,initialFields,Put] using hz)
    by_cases g : i=1
    · subst i; exact (cell 1 (by decide)).trans (by simpa [vals,initialFields,Put] using hz)
    by_cases v : i=0
    · subst i; exact (cell 0 (by decide)).trans (by simpa [vals,initialFields,Put] using hz)
    · simp [initialFields,Put,e,f,g,v] at hz
  · intro i
    apply read
    simpa [zs] using Plane.put_inside src zp (zs a.coeff) (k := i.val) (by simp [zs])

theorem runFromSeed {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257 < fp) :
    let zp := SlidePort.coeffBase fp m d
    let cp := SlidePort.scratchBase fp a .install
    let h := initialFields m d zp cp
    SlideSteps.Fragment prefixCode (control fp cp d) (Represents (facts (SlidePort.seed fp a .install)))
      (fun v => At fp ((SlideFrame.actions allocations).eval h) v ∧
        Data a.coeff zp v ∧ Columns.Stored v cp (C5.completion a.coeff)) := by
  intro zp cp h
  have vz : fp+SlideCalls.frameWords ≤ zp := by dsimp [zp,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase]; omega
  have sep : zp+d ≤ cp := by
    dsimp [cp,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.Entry.slots,zp]
    omega
  have rd : (SlideFrame.actions allocations).ready h := allocationReady m d cp rfl rfl rfl
  apply (prefixPath hp h a.coeff (evalLocal _ h rd (initialLocal m d zp cp)) vz sep rfl rfl rfl rfl).weaken
    (fun u h => fromSeed a fp hp u h)
  exact fun _ => id

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
