import LinftySVP.Layered.Impl.ReduceBasis.SlideAskAllowance

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open private SlideVolume.cover from LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

def squareRow {m d} (B : Mat m d) : Mat 1 d := fun _ j => gsSq B j

theorem start {m d p} (hp : 257<p) (B : Mat m d) (u : Memory) (h : Headers)
    (regs : ∀ i z, h i=some z → u i.reg.val=z) (data : (basis p B).Holds u) :
    Represents ((Gram.layout p m d hp).store h (Gram.Data.start B).grid) u := by
  apply SlideArray.entry (Gram.layout p m d hp) h _ u regs
  intro i q hit
  cases i with
  | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact SlideWire.toPairs B p u data i j
  | _ => contradiction

/-- Read the two registers actually stored by the volume wrapper, including
the bit count in 206 used by the next arithmetic debit. -/
theorem volume {m d} (B : Mat m d) (p k : ℕ) (hp : 257<p) :
    let q := d-k
    let b := (prefixVolume (denominator B) B q).num.natAbs.size
    Rule SlideVolume.arrayCode (Gram.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,reg 230 k,basis p B] [reg 190 (b+1),reg 206 b] := by
  intro q b
  let l := Gram.layout p m d hp
  let h := SlideVolume.inputHeads p m d k
  let a := SlideVolume.powered (Gram.stage B d) (denominator B) q
  let out := SlideVolume.outHeaders (SlideVolume.heads p m d q) B q
  let f := SlideVolume.arrayPath hp B k
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u pre => ?_⟩
  obtain ⟨rows,rank,base,count,data,_⟩ := pre
  have src := start hp B u h (by
    intro i z hit
    by_cases ix : i=70
    · subst i; simp [h,SlideVolume.inputHeads] at hit; subst z; exact (scalar_holds ..).mp count
    · have hs : LLL.basicHeaders p m d i=some z := by simpa [h,SlideVolume.inputHeads,ix] using hit
      exact SlideArray.heads u ((scalar_holds ..).mp rows) ((scalar_holds ..).mp rank) ((scalar_holds ..).mp base) i z hs) data
  obtain ⟨v,j,st,bd,fr,read⟩ := returnFrame l (SlideVolume.cover hp) f w u fit src
  exact ⟨v,j,st,bd,fr,(scalar_holds ..).mpr (read _ _ ((l.port out a.grid 30).trans rfl)),
    (scalar_holds ..).mpr (read _ _ ((l.port out a.grid 46).trans rfl)),trivial⟩

/-- The raw GS table produces the canonical rational pairs of all squared
lengths, with the exact readback address used by tour. -/
theorem squares {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    SlideSteps.Fragment Gram.code (Gram.owned p m d)
      (fun u => SlideDescriptors.Described p m d u ∧ (basis p B).Holds u)
      (SlideMemory.Known [reg 166 (Gram.baseS p m d),basis (Gram.baseS p m d) (squareRow B)]) := by
  let l := Gram.layout p m d hp
  let h := Gram.headers p m d
  let a := Gram.stage B d
  refine ⟨(Gram.tableTrace p hp B).budget,fun w fit u pre => ?_⟩
  have src := start hp B u h (by
    intro i z hit
    apply pre.1 i z
    fin_cases i <;> simp [h,Gram.headers] at hit <;> subst z <;> rfl) pre.2
  obtain ⟨v,j,st,bd,fr,out⟩ := Gram.framed (fun bg => Gram.tablePathWith bg p hp B) w u fit src
  refine ⟨v,j,st,bd,fr,(scalar_holds ..).mpr (out _ _ ((l.port h a.grid 6).trans rfl)),SlideWire.fromPairs _ _ _ ?_,trivial⟩
  intro i c
  have ok : a.grid (.square c)=some (gsSq B c) := by simp [a,Gram.stage,Gram.Data.grid]
  obtain ⟨n,den⟩ := l.known h ok
  obtain rfl : i=0 := Subsingleton.elim .. 
  have addr : l.addr (.square c)=Gram.baseS p m d+2*c.val := by
    simp [l,Gram.layout,Gram.offset,Gram.baseS,Gram.baseG]; ring
  have pair : Rational.Pair v (l.addr (.square c)) (gsSq B c) := ⟨out _ _ n,out _ _ den⟩
  change Rational.Pair v (Gram.baseS p m d+2*((0 : ℕ)*d+c.val)) (gsSq B c)
  simpa only [Nat.zero_mul,Nat.zero_add,addr] using pair

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
