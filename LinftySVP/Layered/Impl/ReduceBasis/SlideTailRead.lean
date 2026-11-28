import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideWire (word changeGrid)
open SlideInstall (Data)

theorem rawBlock {m d} (B : Mat m d) (start len p : ℕ) (hp : 257<p) :
    SlideSteps.Fragment SlideBlock.arrayCode (SlideBlock.owned p m d len)
      (fun u => SlideDescriptors.Basic p m d u ∧ u 182=(start : ℤ) ∧ u 183=(len : ℤ) ∧ Data (word B) p u)
      (fun v => v 184=(SlideBlock.target p m d : ℤ) ∧ Data (word (C5.block B start len)) (SlideBlock.target p m d) v) := by
  let l := SlideBlock.layout p m d len hp (fun _ => none)
  let h := SlideBlock.basicHeaders p m d start len
  let h' := SlideBlock.headers p m d start len
  let f := SlideBlock.arrayPath hp B start len
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u pre => ?_⟩
  have src : Represents (l.store h (SlideBlock.input B)) u := by
    apply SlideArray.entry l h _ u
    · intro i z hit
      fin_cases i <;> simp [h,SlideBlock.basicHeaders] at hit <;> subst z
      exacts [pre.1.1,pre.1.2.1,pre.1.2.2,pre.2.1,pre.2.2.1]
    · rintro (k|k) q hit
      · cases k with
        | basis r j =>
          obtain rfl : B r j=q := Option.some.inj hit
          exact SlideWire.toPairs B p u pre.2.2.2 r j
        | _ => contradiction
      · contradiction
  obtain ⟨v,j,st,bd,fr,out⟩ := returnFrame l (SlideBlock.cover hp _) f w u fit src
  let result := SlideBlock.output B start len
  have pos : v 184=(SlideBlock.target p m d : ℤ) := out _ _ ((l.port h' result 24).trans rfl)
  refine ⟨v,j,st,bd,fr,pos,SlideWire.fromPairs _ _ _ ?_⟩
  intro i c
  have isValue : result (.inr (i,c))=some (C5.block B start len i c) := by simp [result,SlideBlock.output,SlideBlock.stage]
  obtain ⟨n,den⟩ := l.known h' isValue
  exact ⟨out _ _ n,out _ _ den⟩

/-- Pointer, all change words, and both ledger words from the same LLL call.
Array-work funding is independent of this operational return. -/
theorem rawLLL {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    let r := C5.lll B
    SlideSteps.Fragment LLL.arrayCode (LLL.owned p m d)
      (fun u => SlideDescriptors.Basic p m d u ∧ Data (word B) p u)
      (fun v => v 194=(LLL.uBase p m d : ℤ) ∧ v 216=(r.localOps : ℤ) ∧ v 217=(r.peak : ℤ) ∧
        Data (word (changeGrid r.out)) (LLL.uBase p m d) v) := by
  intro r
  let l := LLL.layout p m d hp (fun _ => none)
  let h := LLL.basicHeaders p m d
  let h' := LLL.active p m d 0 r.localOps r.peak (C5.width B)
  let f := LLL.arrayPath hp B
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u pre => ?_⟩
  have src : Represents (l.store h (LLL.bare B).grid) u := by
    apply SlideArray.entry l h _ u (SlideArray.heads u pre.1.1 pre.1.2.1 pre.1.2.2)
    intro k q hit
    rcases k with (k|k)|k
    · cases k with
      | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact SlideWire.toPairs B p u pre.2 i j
      | _ => contradiction
    · cases k <;> simp [LLL.bare,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
    · cases k <;> contradiction
  obtain ⟨v,j,st,bd,fr,out⟩ := returnFrame l (LLL.cover hp _) f w u fit src
  let result := LLL.onlyU (m := m) r.out
  have uPtr : v 194=(LLL.uBase p m d : ℤ) := out _ _ ((l.port h' result 34).trans rfl)
  have ops : v 216=(r.localOps : ℤ) := out _ _ ((l.port h' result 56).trans rfl)
  have pk : v 217=(r.peak : ℤ) := out _ _ ((l.port h' result 57).trans rfl)
  refine ⟨v,j,st,bd,fr,uPtr,ops,pk,SlideWire.fromPairs _ _ _ ?_⟩
  intro i c
  have data := l.known h' (a := result) (k := .inr (.current c i)) (x := (r.out c i : ℚ)) rfl
  exact ⟨out _ _ data.1,out _ _ data.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
