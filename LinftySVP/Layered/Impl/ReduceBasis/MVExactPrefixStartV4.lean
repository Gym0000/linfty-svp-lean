import LinftySVP.Layered.Impl.ReduceBasis.MVExactDescendingV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactLLLFrameV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)
set_option maxHeartbeats 1600000

def firstScratch (fp d : ℕ) := fp+96+2*(d*d)
def startupArea (fp m d : ℕ) := (⟨fp,LLL.limit (firstScratch fp d) m d⟩ : MVTrace.Area)
def prefixStart := seqs ([ConditionProgram.startFrame,SlideMatrices.lll 0 1 2 10]++countParts)

/-- At the first loop head the source and change planes, six saved controls,
empty chunk chain, two ledgers and both descending counters are all live. -/
def loopEntry {m d} (B : Mat m d) (p fp n : ℕ) :=
  initialControls fp ++ [field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 n,
    field fp 10 (fp+96),field fp 11 (firstScratch fp d),field fp 12 (lll B).localOps,
    field fp 13 (lll B).peak,field fp 14 0,field fp 15 0,field fp 16 0,field fp 17 0,
    field fp 40 0,field fp 41 1,field fp 55 d,field fp 54 (min d n),reg 234 (min d n),
    field fp 56 0,field fp 57 0,field fp 58 0,field fp 72 3,field fp 74 5,
    SlideMemory.basis p B,SlideMemory.change (fp+96) (lll B).out]

local macro "startup_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; simp (config := {failIfUnchanged := false}) [lllWrites,numericalBank,RegisterBounds.holes,Face.bankArea,countWrites,show ctl=256 from rfl] <;> omega)
    | (apply park_plane; intro i lo hi; simp [lllWrites,numericalBank,RegisterBounds.holes,Face.bankArea,countWrites,show ctl=256 from rfl] <;> omega)))

private theorem initial_lll_count {m d} (B : Mat m d) (p fp n : ℕ)
    (hp : 257<p) (endB : p+2*(m*d)=fp) (ad : SlideOracleV2.Admissible B) :
    PaidRule (.seq (code (SlideMatrices.lll 0 1 2 10)) (code (seqs countParts)))
      (startupArea fp m d).cells (startFields p m d n fp++[SlideMemory.basis p B])
      (loopEntry B p fp n) ((lll B).work+SlideLLL.wrapperFee m d+22) := by
  let P := firstScratch fp d
  have hp' : 257<P := by dsimp [P,firstScratch]; omega
  have he : fp+96≤P := by dsimp [P,firstScratch]; omega
  have src : Buffer fp P p (2*(m*d)) := ⟨⟨hp,Or.inl endB.le⟩,by omega⟩
  have dst : Buffer fp P (fp+96) (2*(d*d)) := ⟨⟨by omega,Or.inr le_rfl⟩,le_rfl⟩
  have leaf := lll_frame_uniform B fp P p (fp+96) 1 2 10 0 0 (by omega) he src dst
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have keep := leaf.widen (fun _ h => h) (fun _ h => h)
    (Nat.add_le_add_right (k := SlideLLL.wrapperFee m d) (SlideLLL.settled hp' B (SlideLLL.numerical hp' B ad.independent)))
  have room := numericalRoom P m d
  simp only [Nat.zero_add,Nat.zero_max] at keep
  apply startPaid
  apply advancePaid keep
  · unfold startFields initialControls initialLedger; startup_reads
  · intro i h; change i∈Face.bankArea ∪ Finset.Ico fp (LLL.limit P m d)
    simp only [lllWrites,numericalBank,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico] at h ⊢
    rcases h with (((h|h)|h)|h)
    · exact Or.inl h.1
    · right; omega
    · right; omega
    · right; omega
  apply SlideInstall.keepPaid (countdown_uniform fp d n (by omega)) ?_
  · intro u h; apply Journal.read h
    unfold startFields initialControls initialLedger; startup_reads
  · intro u v h fr out
    apply Journal.read (Journal.record h fr out)
    unfold loopEntry startFields initialControls initialLedger
    simp only [firstScratch,List.cons_append,List.nil_append]
    startup_reads
  · intro i h; change i∈Face.bankArea ∪ Finset.Ico fp (LLL.limit P m d)
    simp [Face.bankArea,countWrites,show ctl=256 from rfl] at h ⊢; omega

theorem prefix_start_uniform {m d} (p : ℕ) (B : Mat m d) (count : ℕ)
    (hp : 257<p) (ad : SlideOracleV2.Admissible B) :
    let fp := p+2*m*d
    Paid (code prefixStart) (startupArea fp m d).cells
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount count)))
      (SlideMemory.Known (loopEntry B p fp count)) (104+((lll B).work+SlideLLL.wrapperFee m d+22)) := by
  intro fp
  have room := numericalRoom (firstScratch fp d) m d
  change Paid (.seq (code ConditionProgram.startFrame) _) _ _ _ _
  apply Paid.seq _ (initial_lll_count B p fp count hp (by (dsimp [fp]; ring)) ad)
  apply SlideInstall.keepPaid (start_uniform p B count hp)
  · intro i h
    change i∈Face.bankArea ∪ Finset.Ico fp (LLL.limit (firstScratch fp d) m d)
    simp only [parentWrites,Finset.mem_union,Finset.mem_Ico] at h ⊢
    change i ∈ Face.bankArea ∨ fp ≤ i ∧ i < fp+96 at h
    exact h.imp_right (fun h => ⟨h.1,h.2.trans_le (by (dsimp [firstScratch] at *; omega))⟩)
  · exact fun _ h => h
  · intro u v h fr out
    exact (known_append ..).mpr ⟨out.1,out.2,trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
