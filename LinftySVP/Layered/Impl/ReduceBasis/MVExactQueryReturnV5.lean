import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallCommitV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactScalarBankV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactLargeVisitV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

def returnRegisters (dst work m d : ℕ) := [reg 15 dst,reg 16 work,reg 17 m,reg 18 d]

theorem copy_from_borrow {m d} (D : Mat m d) (z : Coeff d) (work dst : ℕ) (hd : 257<dst) (gap : dst+d≤work) :
    Paid (code SlideQuery.copyCode) (smallCopyWrites dst d)
      (fun u => Known (returnRegisters dst work m d) u ∧ (SlideMemory.basis work D).Holds u ∧
        SlideOracle.Borrow (Mapped.basicArea work m d) d u ∧ SlideOracle.answer u d=z)
      (Known (matrixArgs D work++[reg 170 dst,coeff dst z,reg 216 0])) (9+SlideMeasure.cost d 6) := by
  let I := SlideQuery.Pick (Mapped.basicArea work m d).hi work m d
  let P (i : I) (u : Memory) := Known (returnRegisters dst work m d) u ∧ (SlideMemory.basis work D).Holds u ∧
    u 146=(i.val.val:ℤ) ∧ CoeffAt u i.val.val z
  have family (i : I) := small_copy_fixed D z work dst i.val.val hd gap
    (i.property.imp_right (fun h => (Nat.le_add_right ..).trans h))
  apply (SlideQuery.finitePaid (P := P) family).widen _ (fun _ h => h) le_rfl
  intro u h
  obtain ⟨regs,basis,borrow,answer⟩ := h
  rcases borrow with nil|⟨src,ptr,pos,lo,hi⟩
  · refine ⟨⟨⟨0,Nat.zero_lt_succ _⟩,Or.inl rfl⟩,regs,basis,nil,Or.inl ⟨rfl,?_⟩⟩
    rw [←answer]; funext i; simp [SlideOracle.answer,nil]
  · have start : work+2*m*d ≤ src := Mapped.basic_heap.trans lo
    refine ⟨⟨⟨src,by omega⟩,Or.inr start⟩,regs,basis,ptr,Or.inr ⟨by change 257 < src; omega,?_⟩⟩
    intro i
    simpa [SlideOracle.answer,ptr,show src≠0 by omega] using congrFun answer i

def afterBasicArgs {m d} (D : Mat m d) (fp rp p : ℕ) :=
  physicalCallWords fp rp (rp+5) p m d++[reg 218 (basicMV D).work,reg 217 (basicMV D).peak,SlideMemory.basis p D]

def recordedArgs {m d} (D : Mat m d) (fp rp p : ℕ) :=
  let q := query (@basicMV) D
  [reg 19 fp,reg 216 q.localOps,reg 217 q.peak,reg 218 q.work,coeff (rp+5) q.out]++
    [field rp 0 m,field rp 1 d,field rp 2 p,field rp 3 (rp+5),field rp 4 (basicMV D).work]

def queryAfterWrites (rp d : ℕ) := smallCopyWrites (rp+5) d ∪ numericalBank.erase 218 ∪ SlideQuery.recordCells rp

local macro "after_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [smallCopyWrites,SlideQuery.setupCells,MV.cursors,SlideQuery.copyWrites,
    numericalBank,RegisterBounds.holes,SlideQuery.recordCells,Face.bankArea,show ctl=256 from rfl] at * <;> omega))
local macro "after_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; after_bounds)
    | (apply parkCoeff; intro i lo hi; after_bounds)
    | (apply park_plane; intro i lo hi; after_bounds)))

theorem queryCopyInput {m d} (D : Mat m d) (fp rp p : ℕ) {u : Memory}
    (known : Known (afterBasicArgs D fp rp p) u) :
    Known (returnRegisters (rp+5) p m d) u ∧ (SlideMemory.basis p D).Holds u := by
  refine ⟨known_of_subset ?_ known,known_of_mem known (by simp [afterBasicArgs])⟩
  intro x hx
  simp [returnRegisters] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp [afterBasicArgs,physicalCallWords]

theorem queryCopyRetain {m d} (D : Mat m d) (fp rp p : ℕ) (hr : 257<rp) (_gap : rp+5+d≤p) {u v : Memory}
    (known : Known (afterBasicArgs D fp rp p) u) (fr : SameOutside (smallCopyWrites (rp+5) d) u v) :
    Known (physicalCallWords fp rp (rp+5) p m d++[reg 218 (basicMV D).work,reg 217 (basicMV D).peak]) v := by
  refine transport ?_ fr (known_of_subset (fun _ hx => ?_) known)
  · simp only [physicalCallWords,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true,reg,park_scalar]
    after_bounds
  · simpa [afterBasicArgs,physicalCallWords] using
      (List.mem_append_left [SlideMemory.basis p D] hx)

theorem query_after_basic {m d} (D : Mat m d) (fp rp p : ℕ) (hr : 257<rp) (gap : rp+5+d≤p) :
    let E := queryAfterWrites rp d
    let q := basicMV D
    Paid (code (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode))) E
      (fun u => Known (afterBasicArgs D fp rp p) u ∧ SlideOracle.Borrow (Mapped.basicArea p m d) d u ∧
        SlideOracle.answer u d=q.out)
      (Known (recordedArgs D fp rp p)) (SlideQuery.overhead D q.out) := by
  intro E q
  let dst := rp+5
  let n := width D+zwidth q.out
  let hold := physicalCallWords fp rp dst p m d++[reg 218 q.work,reg 217 q.peak]
  let copied := matrixArgs D p++[reg 170 dst,coeff dst q.out,reg 216 0]
  let M := Known (copied++hold)
  let src := afterBasicArgs D fp rp p
  let P (u : Memory) := Known src u ∧ SlideOracle.Borrow (Mapped.basicArea p m d) d u ∧ SlideOracle.answer u d=q.out
  have hd : 257<dst := by dsimp [dst]; omega
  have first : Paid (code SlideQuery.copyCode) E P M (9+SlideMeasure.cost d 6) := by
    apply SlideInstall.keepPaid (copy_from_borrow D q.out p dst hd gap)
      (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact fun _ h => and_assoc.mp ⟨queryCopyInput D fp rp p h.1,h.2⟩
    · intro u v h fr out
      exact (known_append ..).mpr ⟨out,queryCopyRetain D fp rp p hr gap h.1 fr⟩
  apply first.seq
  let charge := small_charge_frame D q.out p dst q.peak (by omega) hd
  apply startPaid
  apply advancePaid charge
  · dsimp only [M,copied,hold,physicalCallWords]; after_reads
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply SlideInstall.keepPaid (small_record rp dst p m d q.work (arithmeticFee n) hr)
    Finset.subset_union_right _ (fun u v h fr out => ?_)
  · intro u h; apply Journal.read h
    dsimp only [smallRecordArgs,copied,hold,physicalCallWords,n]; after_reads
  · dsimp only [recordedArgs]
    have fields := SlideOracle.query_fields (@basicMV) D
    rw [fields.1,fields.2.2.1,fields.2.2.2, Nat.add_comm (arithmeticFee _) (basicMV D).work]
    rw [show (query (@basicMV) D).localOps=arithmeticFee (width D+zwidth (basicMV D).out) from rfl]
    apply Journal.read (Journal.record h fr out)
    dsimp only [copied,hold,physicalCallWords,smallRecordFields,n,dst,q,matrixArgs,literals]
    simp only [List.cons_append,List.nil_append]
    after_reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
