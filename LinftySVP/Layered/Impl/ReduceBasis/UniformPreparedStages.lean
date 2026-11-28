import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedEndpoint
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightCaller
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReps
import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

/-- Projection of a fragment onto the actual step path under its fixed budget. -/
def StageRuns (t : Text) (P : Memory → Prop) (b : Budget) : Prop :=
  ∀ w, b.fits w → ∀ u, P u → ∃ v k, Steps w t u v k ∧ k≤b.steps

theorem FragmentIn.runs {t P Q D b} (f : FragmentIn t D P Q b) : StageRuns t P b := by
  intro w fit u h
  obtain ⟨v,k,executed,fee,_⟩ := f w fit u h
  exact ⟨v,k,executed,fee⟩

/-- Each precondition describes the actual predecessor's output. In particular
the rank caller supplies the seeded target even though the old RankEntry forgets it. -/
structure PreparedStages {m d} (t : ℕ) (C : Mat m d) (rank meter pick : Budget) : Prop where
  rankRun : StageRuns Rank.body (fun v => UniformPreparedTail.RankEntry C t v ∧ v target.val=0) rank
  meterRun : StageRuns basisWidth (fun v => BasisAt C t (2*d) v ∧ Literals v) meter
  pickRun : let f := rankFacets d C
    StageRuns Pick.body (fun v => UniformPreparedPick.PickIn C f.out t (2*d) (Rank.savedAt t m d) v ∧
      Ledger v f.localOps f.peak) pick

def preparedBudget (rank meter pick : Budget) : Budget := (⟨5,257,2⟩ : Budget).join (rank.join (meter.join pick))

/-- Real assembly of the two initialization blocks, rank loop, basis meter and
selection. The externally supplied postconditions are recovered from this run. -/
theorem preparedStagesIn {m d t : ℕ} (C : Mat m d) {rank meter pick : Budget} (ht : 257<t)
    (rules : PreparedStages t C rank meter pick) :
    FragmentIn Pick.prepared (Pick.preparedWrites t m d) (Represents (facts (Rank.seed t C))) (fun _ => True)
      (preparedBudget rank meter pick) := by
  apply runWithSpec (fun u h => by
    obtain ⟨mat,area⟩ := Rank.seeded t ht C h
    obtain ⟨v,run,fr,_⟩ := Pick.prepared_return C u mat area
    exact ⟨v,run,fr,trivial⟩)
  intro win fit u seed
  simp only [preparedBudget,Budget.fits_join] at fit
  obtain ⟨bootFit,rankFit,meterFit,pickFit⟩ := fit
  obtain ⟨a,b,boot,start,ub,lit,cash⟩ := preparedInitSteps u bootFit.1 bootFit.2
  obtain ⟨mat,area⟩ := Rank.seeded t ht C seed
  have matB := mat.keepBank ub (by decide) (by decide)
  have areaB := (ub _ (by decide)).trans area
  obtain ⟨c,k,rk,kr⟩ := rules.rankRun win rankFit b ⟨⟨matB,lit,areaB,cash⟩,(ub _ (by decide)).trans (rankSeedTarget C ht seed)⟩
  obtain ⟨c',reference,_,_,_,packed,bill,matC,litC,fac,n⟩ := Rank.body_path Filter.body_correct C matB lit areaB 0 0 cash
  obtain rfl : c=c' := reference.memory rk
  obtain ⟨e,l,me,le⟩ := rules.meterRun win meterFit c ⟨matC,litC⟩
  obtain ⟨e',measure,ce,width⟩ := basisWidth_path C t (2*d) c matC litC
  obtain rfl : e=e' := measure.memory me
  let f := rankFacets d C
  have sv : 257<Rank.savedAt t m d := by unfold Rank.savedAt; omega
  have before : UniformPreparedPick.PickIn C f.out t (2*d) (Rank.savedAt t m d) e := by
    refine ⟨matC.keepBank ce (by decide) (by decide),width,local_literals (ce.mono (by decide : widthWrites⊆locals 153)) litC,
      (ce _ (by decide)).trans fac,(ce _ (by decide)).trans n,packed.keep ce ?_⟩
    intro i hit written
    have lo := (Finset.mem_Ico.mp hit).1
    have hi := (Finset.mem_Ico.mp ((by decide : widthWrites ⊆ Face.bankArea) written)).2
    omega
  have old : Ledger e f.localOps f.peak := by simpa only [Nat.zero_add,Nat.zero_max] using bill.keep ce (by decide) (by decide)
  obtain ⟨v,j,sel,jp⟩ := rules.pickRun win pickFit e ⟨before,old⟩
  have path : Steps win Pick.prepared u v _ := boot.seq (start.seq
    ((rk.seq (me.seq (sel.seq (Steps.skip _ _)))).seq (Steps.skip _ _)))
  refine ⟨_,_,path,?_⟩
  change 3+(2+((k+(l+(j+0)))+0))≤5+(rank.steps+(meter.steps+pick.steps))
  omega

abbrev StepFn := ∀ {m d : ℕ}, ℕ → Mat m d → ℕ
abbrev WordFn := ∀ {m d : ℕ}, Mat m d → ℕ

/-- Combine three separately bounded positive-rank stages; zero rank uses
the closed execution. Each address allowance is counted once in the maximum. -/
theorem endpointOfStages (rs ms ps : StepFn) (rw mw pw : WordFn)
    (stages : ∀ {m r} (t : ℕ) (C : Mat m (r+1)), 257<t →
      PreparedStages t C ((UniformPreparedResources.ofBounds @rs @rw).budget t C)
        ((UniformPreparedResources.ofBounds @ms @mw).budget t C) ((UniformPreparedResources.ofBounds @ps @pw).budget t C)) :
    UniformPreparedSpec.Endpoint (resources (fun t C => 5+(rs t C+(ms t C+ps t C))) (fun C => max (rw C) (max (mw C) (pw C)))) := by
  apply endpointOfPositive
  intro m r t C ht
  let T := Rank.limit t m (r+1)
  have w := Rank.work_le_limit t m (r+1)
  have low : 257≤T := by dsimp only [Rank.workAt,Rank.savedAt] at w; dsimp only [T]; omega
  refine ⟨_,(preparedStagesIn C ht (stages t C ht)).widen (le_refl _) ?_ ?_⟩
  · change max 257 (max T (max T T))≤T; omega
  · change max 2 (max (rw C+addressBits T+2) (max (mw C+addressBits T+2) (pw C+addressBits T+2)))≤
      max (rw C) (max (mw C) (pw C))+addressBits T+2
    simp only [max_le_iff]
    exact ⟨by omega,Nat.add_le_add_right (Nat.add_le_add_right (le_max_left ..) _) _,
      Nat.add_le_add_right (Nat.add_le_add_right ((le_max_left ..).trans (le_max_right ..)) _) _,
      Nat.add_le_add_right (Nat.add_le_add_right ((le_max_right ..).trans (le_max_right ..)) _) _⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
