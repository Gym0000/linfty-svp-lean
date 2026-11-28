import LinftySVP.Layered.Impl.ReduceBasis.MVExactInputFrontV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactChunkHistoryV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code)

def exactInputsWrites (parent c m d : ℕ) := frontWrites parent c m d ∪ Face.bankArea

theorem exact_inputs_room (parent c m d : ℕ) (hf : 257 < parent) (sep : parent+96+2*(d*d) ≤ c) :
    Mapped.Room c (parent+96) (c+2*(m*d)) m d :=
  ⟨by omega,by omega,le_rfl,by omega⟩

/-- From the physical flattened prefix result, all of exactInputs runs in
the original banked program: allocation, B*U, width, header and history sum. -/
theorem exact_inputs_uniform {m d} (B : Mat m d) (s : Run (Change d)) (parent p dir c : ℕ)
    (hp : 257 < p) (endB : p+2*(m*d)=parent) (sep : parent+96+2*(d*d) ≤ c) (hd : 257 < dir) :
    let up := parent+96
    let fp := c+2*(m*d)
    Paid (code ConditionProgram.exactInputs) (exactInputsWrites parent c m d)
      (fun u => SlideMemory.Known (frontInputs B s parent p up dir c) u ∧ DurableDir up c dir s.calls u)
      (fun v => Mapped.Input B s c up fp dir s.calls.length v ∧ DirectoryBelow fp dir s.calls v)
      (inputFee B s.out+(38+13*s.calls.length)) := by
  intro up fp
  have finish := exact_finish_uniform B s parent c up fp dir (by omega) (by omega) (by (dsimp [up]; omega)) hd
  apply paid_relink exact_inputs_regroup
  apply Paid.seq (Q := fun v => HeaderStored B s parent c up fp dir v ∧
    SlideInstall.Data (SlideWire.word (C5.applyChange B s.out)) c v ∧
    SlideInstall.Data (SlideWire.word (SlideWire.changeGrid s.out)) up v ∧ DirectoryBelow fp dir s.calls v)
  · apply SlideInstall.keepPaid (input_front_uniform B s parent p dir c hp endB sep) Finset.subset_union_left (fun _ h => h.1)
    intro u v h fr out
    simp only [frontStored,known_cons,known_nil,and_true,reg,field,scalar_holds,Nat.add_zero] at out
    obtain ⟨parentPtr,widthB,changePtr,directory,count,rows,dim,source,cursor,ops,peak,product,change⟩ := out
    refine ⟨⟨parentPtr,widthB,changePtr,directory,count,rows,dim,source,cursor,ops,peak⟩,product,change,?_⟩
    apply DirectoryBelow.enlarge (hi := fp) _ (Nat.le_add_right ..)
    apply h.2 v
    intro i lo hi
    apply fr
    simp [frontWrites,numericalBank,Face.bankArea]
    dsimp [up] at lo
    omega
  · exact SlideInstall.keepPaid finish Finset.subset_union_right (fun _ h => h) (fun _ _ _ _ out => out)

/-- The initial two instructions of exactText really install the full count
without relying on the two incoming scratch words. -/
theorem exact_count_seed {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) :
    Paid (block [.const 150 0,.add 251 161 150]) {150,251} (Represents (facts (Rank.seed p B)))
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount d))) 2 := by
  let os : Ops := [.const 150 0,.add 251 161 150]
  have cols (u : Memory) (h : Represents (facts (Rank.seed p B)) u) : u 161=(d:ℤ) :=
    (Rank.seeded p hp B h).1.columns
  apply Paid.block (os := os) _ (by simp [os,Named.Op.lower])
  apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
  · intro u v h g
    simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,cols u h,cols v g]
  · intro u h
    have fr : SameOutside ({150,251} : Finset ℕ) u (evalBlock os u) :=
      evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
    refine ⟨fr,?_⟩
    rw [ArrayAudit.facts_insert]
    intro i z hit
    by_cases count : i=251
    · subst i
      obtain rfl : (d:ℤ)=z := Option.some.inj (by simpa [ConditionPort.prefixCount,Put] using hit)
      simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cols u h]
    · have raw : facts (Rank.seed p B) i=some z := by
        simpa [ConditionPort.prefixCount,Put,count] using hit
      have spare : i≠150 := by
        rintro rfl
        rw [Condition.seed_gap (i := 150) B hp (by decide) (Or.inl (by decide))] at raw
        contradiction
      exact (fr i (by simp [spare,count])).trans (h i z raw)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
