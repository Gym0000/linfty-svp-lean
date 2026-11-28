import LinftySVP.Layered.Impl.ReduceBasis.MVExactInputRunV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPublishV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)

/-- The physical prefix finishes with a directory and a first free word.
The highest temporarily written address can exceed the final cursor. -/
structure PrefixLayout where
  directory : ℕ
  cursor : ℕ
  top : ℕ
  deriving Inhabited

def prefixArea (parent : ℕ) (l : PrefixLayout) : MVTrace.Area := ⟨parent,l.top⟩

def PrefixPath {m d} (p : ℕ) (B : Mat m d) (count : ℕ) (l : PrefixLayout) :=
  let parent := p+2*m*d
  let s := conditionPrefix B count
  257 < l.directory ∧ parent+96+2*(d*d) ≤ l.cursor ∧
    Fragment (code (ConditionProgram.prefixCode Mapped.basicCode)) (prefixArea parent l).cells
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount count)))
      (fun u => SlideMemory.Known (frontInputs B s parent p (parent+96) l.directory l.cursor) u ∧
        DurableDir (parent+96) l.cursor l.directory s.calls u)

def fullFront := Named.Stmt.seq (block [.const 150 0,.add 251 161 150])
  (code (.seq (ConditionProgram.prefixCode Mapped.basicCode) ConditionProgram.exactInputs))

/-- This is the actual front count on a legal completion, so unused slack
can pass between operations within the same physical return. -/
def FrontFunded {m d} (p : ℕ) (B : Mat m d) :=
  ∀ u, Represents (facts (Rank.seed p B)) u →
    Executed.count fullFront u ≤ (conditioner B).work+arithmeticFee (width B+zwidth (exactMV B).out)

def exitFrame (l : PrefixLayout) (m d : ℕ) := l.cursor+2*(m*d)
def joinedArea (parent : ℕ) (l : PrefixLayout) (m d : ℕ) : MVTrace.Area :=
  let fp := exitFrame l m d
  ⟨parent,max l.top (max (LLL.limit fp m d) (Rank.limit (Mapped.preparedBase fp d) m d))⟩

private theorem before_tail {m d} (p : ℕ) (B : Mat m d) (l : PrefixLayout) (hp : 257<p)
    (prefixRun : PrefixPath p B d l) (paid : FrontFunded p B) :
    let parent := p+2*m*d
    let fp := exitFrame l m d
    Paid fullFront (joinedArea parent l m d).cells (Represents (facts (Rank.seed p B)))
      (fun u => Mapped.Input B (conditioner B) l.cursor (parent+96) fp l.directory (conditioner B).calls.length u ∧
        DirectoryBelow fp l.directory (conditioner B).calls u)
      ((conditioner B).work+arithmeticFee (width B+zwidth (exactMV B).out)) := by
  intro parent fp
  obtain ⟨hd,sep,pre⟩ := prefixRun
  have post := uniformPaid (exact_inputs_uniform B (conditioner B) parent p l.directory l.cursor hp (by (dsimp [parent]; ring)) sep hd)
  let ar := joinedArea parent l m d
  have seed := SlideCount.retain (uniformPaid (exact_count_seed p B hp)) (E := ar.cells)
    ((by decide : ({150,251} : Finset ℕ) ⊆ Face.bankArea).trans Finset.subset_union_left) (fun _ _ _ _ h => h)
  have prefixExec := SlideCount.retain pre (E := ar.cells) (Finset.union_subset_union (fun _ => id)
    (Finset.Ico_subset_Ico le_rfl (le_max_left ..))) (fun _ _ _ _ h => h)
  have area : exactInputsWrites parent l.cursor m d ⊆ ar.cells := by
    intro i h
    have bound := numericalRoom fp m d
    have cap : LLL.limit fp m d ≤ ar.hi := (le_max_left ..).trans (le_max_right ..)
    change parent+96+2*(d*d) ≤ l.cursor at sep
    have e : fp=l.cursor+2*(m*d) := rfl
    change i∈Face.bankArea ∪ Finset.Ico parent ar.hi
    simp only [exactInputsWrites,frontWrites,numericalBank,Finset.mem_union,Finset.mem_sdiff,
      Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with (((bank|slot)|scratch)|bank)
    · exact Or.inl bank.1
    · right; omega
    · right; change l.cursor ≤ i ∧ i < LLL.limit fp m d at scratch; omega
    · exact Or.inl bank
  obtain ⟨b,run⟩ := seed.seq (prefixExec.seq (SlideCount.retain post area (fun _ _ _ _ out => out)))
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,_,fr,out⟩ := run w fit u h
  exact ⟨v,k,st,Executed.of_steps (t := fullFront) st ▸ paid u h,fr,out⟩

theorem exact_transaction {m d} (p : ℕ) (B : Mat m d) (l : PrefixLayout) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    (prefixRun : PrefixPath p B d l) (funds : FrontFunded p B) (limit : ℕ)
    (prepared : TailPrepared B (conditioner B) (exitFrame l m d) (p+2*m*d+96) l.directory (conditioner B).calls.length limit) :
    let ar := joinedArea (p+2*m*d) l m d
    Paid (ConditionProgram.exactText Mapped.basicCode) ar.cells (Represents (facts (Rank.seed p B)))
      (fun v => SlideOracle.Borrow ar d v ∧ SlideOracle.decode v d=exactMV B ∧
        v 218=((exactMV B).work:ℤ) ∧ v 217=((exactMV B).peak:ℤ))
      ((query (@exactMV) B).work+SlideOracleV2.extra B) := by
  intro ar
  let parent := p+2*m*d
  let fp := exitFrame l m d
  have sep : parent+96+2*(d*d) ≤ l.cursor := prefixRun.2.1
  have room := exact_inputs_room parent l.cursor m d (by (dsimp [parent]; omega)) sep
  have tail := tail_uniform_envelope B ad room prepared
  have top : Rank.limit (Mapped.preparedBase fp d) m d ≤ ar.hi := (le_max_right ..).trans (le_max_right ..)
  have origin : parent ≤ fp := by dsimp [fp,exitFrame]; omega
  have suffix := SlideInstall.keepPaid tail (E := ar.cells) (Finset.union_subset_union (fun _ => id)
    (Finset.Ico_subset_Ico origin top)) (fun _ h => h) (fun u v _ _ out => by
      obtain ⟨dst,ptr,pos,lo,hi,_⟩ := out.1.ptr
      have low : parent ≤ dst := by dsimp [Mapped.answerBase] at lo; omega
      have high := Mapped.planeEnd (Mapped.preparedBase fp d) m d
      exact show SlideOracle.Borrow ar d v ∧ SlideOracle.decode v d=exactMV B ∧ v 218=((exactMV B).work:ℤ) ∧ v 217=((exactMV B).peak:ℤ) from
        ⟨Or.inr ⟨dst,ptr,pos,low,hi.trans ((Nat.le_add_right ..).trans (high.trans top))⟩,out.2.2,out.1.work,out.1.peak⟩)
  rw [←exact_balance B]
  apply paid_relink _ ((before_tail p B l hp prefixRun funds).seq suffix)
  intro pc
  simp only [fullFront,ConditionProgram.exactText,Grid.Link.fragment_seq,Grid.Link.size_seq,
    List.append_assoc,Nat.add_assoc]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
