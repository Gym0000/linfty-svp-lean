import LinftySVP.Layered.Enumeration.Impl.Collect.Seed
import LinftySVP.Layered.Enumeration.Impl.Collect.Export

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit

/-- The post-layout part of coordinate packet staging, including its backlink. -/
def PrepareCopySteps : Prop :=
  ∀ (p : Prices) (a : Input) (w : Window) (b : Candidate a.B) (x : Vec a.n) (m : Memory),
    let parent := updatePayload p a b x
    w.hi ≤ (rootWindow a).hi → WordBound a (wordsV x) →
    sized w a 5 parent → PacketData w parent m → ParentRegisters p a w parent m →
    Path (p.window a) (footprint w)
      (.seq (block prepareLayout) (.seq (copyFrom 143 145 144)
        (.seq (copyFrom 116 146 114) (block prepareHead)))) m
      (8*(coordinatePayload a x).length+27) (stagedCoordinateWords p a w b x)

theorem prepareCoreOfCopy (copy : PrepareCopySteps) : PrepareCore := by
  intro p a w b x m hi word fit pk
  let parent := updatePayload p a b x
  have split : parent = (updateBefore a b ++ wordsV x) ++ p.handle a := updatePayload_eq p a b x
  have dat : PacketData w parent m := pk
  obtain ⟨u,k,layout,paid,frame,dat,regs⟩ := parentLayout_path (updateBefore a b) x hi (split ▸ dat)
  rw [← split] at dat regs
  obtain ⟨v,j,run,hj,f,out⟩ := copy p a w b x u hi word fit dat regs
  have sub : parentRegisters ⊆ Finset.range 258 := by decide
  exact ⟨v,k+j,layout.seq run,by unfold prepareFee; rw [coordinatePayload_length] at hj; omega,
    (frame.mono (sub.trans (bankSubset w))).trans f,out⟩

/-- The physical transactions still required by this lane. -/
structure RemainingTransactions : Prop where
  seedRecord : SeedJournalSteps
  prepareCopy : PrepareCopySteps
  accept : AcceptCore

def collectExportOfTransactions (remaining : RemainingTransactions) : CollectExport :=
  collectExportOf
    ⟨seedStepsOfJournal remaining.seedRecord,prepareCoreOfCopy remaining.prepareCopy,remaining.accept⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
