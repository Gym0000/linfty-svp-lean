import LinftySVP.Layered.Impl.ReduceBasis.UniformMappedMeters
import LinftySVP.Layered.Impl.ReduceBasis.UniformMappedTransport

/-! Uniform completion-independent execution of the unchanged mapped tail.
The only extra frontier fact beyond `Mapped.Selection` is a bound on the
borrowed pointer. No initial value of unused scratch cells is prescribed. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedTail
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Mapped
set_option maxRecDepth 12000

def code : Text := seqs [joinCost,measure,transport]

def Input {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n limit : ℕ) (u : Memory) : Prop :=
  Selection B s fp up desc n u ∧ ∃ sp < limit, u 146=(sp : ℤ)

theorem atPointer {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n sp : ℕ)
    (hu : 257<up) (sep : up+2*(d*d)≤fp) :
    Fragment code (tailWrites fp m d)
      (fun u => Selection B s fp up desc n u ∧ u 146=(sp : ℤ))
      (Result (mappedSVP B s) fp (nested s) desc n) := by
  have first := SlideCount.retain (UniformMappedMeters.fragment B s fp up desc n sp (by omega) hu)
    (show costRegs⊆tailWrites fp m d from
      (by decide : costRegs⊆Face.bankArea).trans Finset.subset_union_left) (fun _ _ _ _ h => h)
  have last := (UniformMappedTransport.fragment B s fp up desc n sp hu sep).seq
    (SlideSwitch.skip (tailWrites fp m d) (Result (mappedSVP B s) fp (nested s) desc n))
  obtain ⟨b,run⟩ := first.seq last
  have eq : Grid.Link.Equiv (.seq (seqs [joinCost,measure]) (.seq transport .skip)) code := by
    intro pc
    simp only [code,seqs,List.foldr_cons,List.foldr_nil,Grid.Link.fragment_seq,Grid.Link.size_seq,
      Grid.Link.fragment_skip,Grid.Link.size_skip,List.append_nil,List.append_assoc,Nat.add_zero,Nat.add_assoc]
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,bd,fr,out⟩ := run w fit u h
  exact ⟨v,k,Grid.Link.steps eq st,bd,fr,out⟩

/-- `limit` is fixed from the input before any completion or pricing window.
The borrowed address itself may still vary between completions. -/
theorem fragment {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n limit : ℕ)
    (hu : 257<up) (sep : up+2*(d*d)≤fp) :
    Fragment code (tailWrites fp m d) (Input B s fp up desc n limit)
      (Result (mappedSVP B s) fp (nested s) desc n) := by
  have all := UniformSupport.boundedPointer limit (fun sp _ => atPointer B s fp up desc n sp hu sep)
  exact all.weaken (by rintro u ⟨h,sp,bd,ptr⟩; exact ⟨sp,bd,h,ptr⟩) (fun _ => id)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformMappedTail
