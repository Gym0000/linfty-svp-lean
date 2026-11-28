import LinftySVP.Layered.Impl.ReduceBasis.MVExactCommittedV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPrepareChildV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code Aligned virtual)
open ArrayAudit (facts)
open SlideShort

/-- Local physical simulations can compose directly on the original seed.
They need only agree on the terminating count and bank correspondence. -/
def PairedShort {m d} (D : Mat m d) (child top : ℕ) :=
  let t := ChildText.short Mapped.basicCode
  let a := Mapped.shortArgs D
  ∃ b : Budget, ∀ w, b.fits w → ∀ u, Represents (facts (SlidePort.seed child a .shortVia)) (virtual u) →
    ∃ v j, Steps w (code t) u v j ∧ SameOutside (Face.bankArea ∪ Finset.Ico child top) u v ∧
      ∃ original v₀, Steps original t (virtual u) v₀ j ∧ Aligned v₀ v

def shortSaved {m d} (D : Mat m d) (child : ℕ) (v : Memory) :=
  let a := Mapped.shortArgs D
  let s := shortVia (@basicMV) D (half d)
  ChildFields child s.localOps s.peak (SlidePort.outputBase child m d) s.calls.length v ∧
    SlideInstall.Data s.out (SlidePort.outputBase child m d) v ∧
    DurableDir child (SlidePort.scratchBase child a .shortVia) (SlidePort.descBase child m d) s.calls v

/-- Recover durable records and actual charges from the published virtual
canonical return. No sparse replay table or new oracle is required here. -/
theorem short_of_local (basic : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (child top : ℕ)
    (hc : 257 < child) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (localRun : PairedShort D child top) :
    let a := Mapped.shortArgs D
    Paid (code (ChildText.short Mapped.basicCode)) (Face.bankArea ∪ Finset.Ico child top)
      (fun u => Represents (facts (SlidePort.seed child a .shortVia)) (virtual u))
      (shortSaved D child) (shortVia (@basicMV) D (half d)).work := by
  intro a
  let provider := SlideOracleV2.basicProvider basic
  let s := shortVia (@basicMV) D (half d)
  let l := canonical (@basicMV) a child hc
  have origin : child=l.fp := rfl
  obtain ⟨hq,hk,_⟩ := SlideOracleV2.half_range large
  obtain ⟨_,b,charged⟩ := short_returns basic child D (half d) ad hq hk (basic_exact _) hc
  obtain ⟨k,original⟩ := SlideVisitV2.physical (@basicMV) provider a child hc ad hq hk (basic_exact _)
  obtain ⟨budget,run⟩ := localRun
  refine ⟨budget,fun w fit u hu => ?_⟩
  obtain ⟨v,j,physical,frame,w₀,x,path,al⟩ := run w fit u hu
  obtain ⟨_,j₁,measured,_,bill,_⟩ := charged b.window b.fits_window _ hu
  obtain ⟨x',_,real,_,_,out⟩ := original k.window k.fits_window _ hu
  have stored : WithHistory l (resultWords l s) s.calls x := (uniqueMemory path real) ▸ out
  have de : l.desc+5*s.calls.length ≤ l.data := by
    have h := l.descEnd
    dsimp only [s]; rw [SlideShort.model]
    simpa only [a,Mapped.shortArgs,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] using h
  have ze : l.data+SlidePort.wordsUsed s.calls ≤ l.up := by
    dsimp only [s]; rw [SlideShort.model,SlideDurable.used_append]
    simpa [a,Mapped.shortArgs,SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc,Nat.add_assoc] using (l.dataEnd)
  have logs := durable_of_packed (floor := child) (limit := l.up) s.calls stored.2 hc
    (by short_layout l) (by short_layout l) (de.trans (by short_layout l)) ze
  have durable : DurableDir child l.up l.desc s.calls v := DurableDir.keep logs (fun i lo _ => al.high_word (by omega))
  have vals := stored.1
  simp only [resultWords,known_cons,known_nil,and_true,reg,field,scalar_holds] at vals
  obtain ⟨fp,dest,ops,peak,_,_,count,ans⟩ := vals
  have dh : child ≤ l.dst := by short_layout l
  refine ⟨v,j,physical,(unique_steps path measured).le.trans bill,frame,?_,?_,durable⟩
  · exact ⟨(al 3).trans fp,(al.high_word (by omega)).trans ops,(al.high_word (by omega)).trans peak,
      (al.high_word (by omega)).trans dest,(al.high_word (by omega)).trans count⟩
  · intro i; exact (al.high_word (j := l.dst+i.val) (by omega)).trans (ans i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
