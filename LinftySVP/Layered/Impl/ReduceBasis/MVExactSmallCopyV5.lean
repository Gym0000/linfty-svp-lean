import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallOracleV4
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

def copyReturnRegs (work dst m d : ℕ) :=
  literals++[reg 160 m,reg 161 d,reg 164 work,reg 162 (2*d),reg 170 dst,reg 216 0]

theorem small_copy_setup (work dst m d : ℕ) :
    PaidRule (code (block SlideQuery.setupOps)) SlideQuery.setupCells
      [reg 15 dst,reg 16 work,reg 17 m,reg 18 d] (copyReturnRegs work dst m d) 9 := by
  let os : Ops := [.const 44 0,.const 45 1,.const 46 2,.add 160 17 44,.add 161 18 44,
    .add 162 18 18,.add 164 16 44,.add 170 15 44,.const 216 0]
  change PaidRule (block os) _ _ _ os.length
  apply Paid.block (det := by simp [os,Named.Op.lower])
  apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
  · intro u v hu hv
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    obtain ⟨a,b,c,e⟩ := hu
    obtain ⟨f,g,h,i⟩ := hv
    simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,a,b,c,e,f,g,h,i]
  · intro u hu
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at hu
    obtain ⟨a,b,c,e⟩ := hu
    refine ⟨evalBlock_frame (by simp [SlideQuery.setupCells,os,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [copyReturnRegs,literals,SlideMemory.Known,reg,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,a,b,c,e]
    omega

def smallCopyWrites (dst d : ℕ) := SlideQuery.setupCells ∪ (MV.cursors 116 117 ∪ SlideQuery.copyWrites dst d)

theorem small_copy_fixed {m d} (D : Mat m d) (z : Coeff d) (work dst src : ℕ)
    (hd : 257<dst) (gap : dst+d≤work) (sep : src=0 ∨ work ≤ src) :
    Paid (code SlideQuery.copyCode) (smallCopyWrites dst d)
      (fun u => Known [reg 15 dst,reg 16 work,reg 17 m,reg 18 d] u ∧
        SlideInstall.Data (SlideWire.word D) work u ∧ u 146=(src:ℤ) ∧ CoeffAt u src z)
      (Known (matrixArgs D work++[reg 170 dst,coeff dst z,reg 216 0])) (9+SlideMeasure.cost d 6) := by
  let S := [reg 15 dst,reg 16 work,reg 17 m,reg 18 d]
  let P := fun u => Known S u ∧ SlideInstall.Data (SlideWire.word D) work u ∧ u 146=(src:ℤ) ∧ CoeffAt u src z
  let M := fun u => Known (copyReturnRegs work dst m d) u ∧
    SlideInstall.Data (SlideWire.word D) work u ∧ u 146=(src:ℤ) ∧ CoeffAt u src z
  have one : Paid (code (block SlideQuery.setupOps)) (smallCopyWrites dst d) P M 9 := by
    apply SlideInstall.keepPaid (small_copy_setup work dst m d) Finset.subset_union_left (fun _ h => h.1)
    intro u v h fr out
    have same (i : ℕ) (hi : 257 < i) := fr i (by simp [SlideQuery.setupCells]; omega)
    refine ⟨out,fun i => (same _ (by omega)).trans (h.2.1 i),(fr _ (by decide)).trans h.2.2.1,?_⟩
    rcases h.2.2.2 with zero|⟨nz,rd⟩
    · exact Or.inl zero
    · exact Or.inr ⟨nz,fun i => (same _ (by omega)).trans (rd i)⟩
  apply Paid.seq one
  apply SlideInstall.keepPaid (SlideQuery.borrowedCopy z src dst hd (sep.imp_right (fun h => gap.trans h))) Finset.subset_union_right
  · intro u (h : M u)
    have regs := h.1
    simp only [copyReturnRegs,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at regs
    obtain ⟨z₀,z₁,_,_,rank,_,_,out,_⟩ := regs
    exact ⟨⟨h.2.2.1,out,h.2.2.2⟩,rank,z₀,z₁⟩
  · intro u v (h : M u) fr out
    have bank : ∀ i, i ≤ 216 → i≠48 → i≠116 → i≠117 → i≠118 → v i=u i := by
      intro i cap a b c e; apply fr
      simp [MV.cursors,SlideQuery.copyWrites,show ctl=256 from rfl]; omega
    have regs := h.1
    simp only [copyReturnRegs,literals,matrixArgs,List.cons_append,List.nil_append,
      known_cons,known_nil,and_true,reg,scalar_holds] at regs ⊢
    obtain ⟨a,b,c,e,f,g,i,j,k⟩ := regs
    refine ⟨(bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans b,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans c,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans f,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans g,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans i,?_,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans j,out,
      (bank _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans k⟩
    change SlideInstall.Data (SlideWire.word D) work v
    intro t
    exact (fr (work+t.val) (by simp [MV.cursors,SlideQuery.copyWrites,show ctl=256 from rfl]; omega)).trans (h.2.1 t)

private def queryMeterProof : BankProof SlideQuery.chargeCode where
  tree := eval% lookupFor (numericInstructions SlideQuery.chargeCode) matrixEntry
  size := eval% (numericInstructions SlideQuery.chargeCode).length+1
  tested := by decide +kernel
  entry := by rfl

theorem small_charge {m d} (D : Mat m d) (z : Coeff d) (work dst pk : ℕ) (hw : 257<work) (hd : 257<dst) :
    PaidRule (code SlideQuery.chargeCode) numericalBank
      (matrixArgs D work++[reg 170 dst,coeff dst z,reg 216 0,reg 217 pk])
      [reg 216 (arithmeticFee (width D+zwidth z)),reg 217 (max pk (width D+zwidth z))] (queryMeterFee D z) := by
  apply queryMeterProof.sharpen (paidQueryMeter D z work dst pk hw hd)
  intro u h
  have head := ((known_append ..).mp h).1
  simp only [matrixArgs,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at head
  exact matrix_holds hw head.2.2.2.1 head.2.2.2.2.1 head.2.2.2.2.2.1

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
