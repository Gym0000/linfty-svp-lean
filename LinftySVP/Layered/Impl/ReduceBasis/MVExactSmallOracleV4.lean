import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallAskV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)

theorem basic_text_fixed : code Mapped.basicCode=Mapped.basicCode := by rfl

def smallQueryHead (t : Text) : Text := .seq (code (seqs smallSetupParts)) (.seq
  (code (seqs (SlideAsk.prepareTexts 0 55 20))) (code t))

def smallQueryRest : Text := .seq (code (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode)))
  (.seq (code (seqs (SlideAsk.returnTexts 0 55 21))) (code (seqs [SlideWorkspace.move 75 16])))

/-- The returned basic solver is precisely the nested occurrence in the
installed small arm. What remains there is its wrapper and parent commit. -/
theorem small_query_split (t : Text) : Grid.Link.Equiv (.seq (smallQueryHead t) smallQueryRest)
    (code (ConditionProgram.shortCall t)) := by
  let A := smallSetupParts.map code
  let P := (SlideAsk.prepareTexts 0 55 20).map code
  let C := code (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode))
  let R := code (seqs (SlideAsk.returnTexts 0 55 21))
  let E := code (seqs [SlideWorkspace.move 75 16])
  change Grid.Link.Equiv (.seq (.seq (seqs A) (.seq (seqs P) (code t))) (.seq C (.seq R E)))
    (SlideLink.before A (.seq (SlideLink.before P (.seq (.seq (code t) C) R)) E))
  intro pc
  simp only [SlideLink.instructions,SlideLink.size,Grid.Link.fragment_seq,Grid.Link.size_seq,Nat.add_assoc,List.append_assoc]

def smallQueryInput {m d} (D : Mat m d) (fp cur src : ℕ) := initialControls fp++
  [field fp 0 m,field fp 55 d,field fp 20 src,field fp 11 cur,SlideMemory.basis src D]

private theorem stage_small {m d} (D : Mat m d) (fp cur src : ℕ) (hf : 257 < fp) (fresh : fp+96 ≤ cur)
    (fromD : Buffer fp cur src (2*(m*d))) : PaidRule (code (seqs smallSetupParts)) (smallSetupWrites fp)
      (smallQueryInput D fp cur src) (directAskArgs D fp cur src) 55 := by
  have sh := fromD.high
  have sf : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src := fromD.separated
  apply SlideInstall.keepPaid (small_setup_uniform fp cur m d hf) (fun _ => id)
  · intro _ h; apply known_of_subset _ h
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [smallQueryInput,initialControls]
    · simp at mem
      rcases mem with rfl|rfl|rfl <;> simp [smallQueryInput]
  · intro u v h fr out
    have entry : Journal.At (.entry (smallQueryInput D fp cur src)) u := fun _ hit => known_of_mem h hit
    apply Journal.read (Journal.record entry fr out)
    simp only [smallQueryInput,directAskArgs,smallReady,initialControls,askWork,List.cons_append,List.nil_append]
    slide_read_sources
    all_goals first
      | (apply (park_scalar ..).mpr; simp [smallSetupWrites] <;> omega)
      | (apply park_plane; intro i lo hi; simp [smallSetupWrites]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
