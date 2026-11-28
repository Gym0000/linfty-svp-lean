import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLMul
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMeters
import LinftySVP.Layered.Proofs.C5.WidthsExplicitPassOperands

/-! Relate the physical LLL visits to the proved width induction and
to the remaining ledger of this very LLL execution. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 Preprocessing C5.Widths
open private C5.Widths.visit_magnitude from LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL
open private C5.ArithmeticProof.initial_basis from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem physical_visit {m d f A U ops pk} {B : Mat m d} (h : Kern2.Visit B f A U ops pk) :
    A = applyChange B U ∧ LLLVisit B f U ∧ LLL.tailLoop B f A U ops pk=lll B := by
  induction h with
  | start => exact ⟨(C5.ArithmeticProof.initial_basis ..).symm,.start,LLL.fromBasis_eq B⟩
  | @swap n A U ops pk i j _ hit ih =>
    obtain ⟨eq,math,tail⟩ := ih
    have e : applyChange B (LLL.updated A U)=reduceSuffix A 0 := by
      unfold LLL.updated
      rw [LLL.apply_combine,←eq]
      rfl
    refine ⟨by rw [LLL.apply_swap,e],?_,?_⟩
    · rw [←LLL.combine_swap,eq]
      exact .swap math (eq ▸ hit)
    · simpa only [LLL.tailLoop,hit,LLL.updated] using tail

private theorem tail_ledger {m d} (B : Mat m d) (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ) :
    ops ≤ (LLL.tailLoop B n A U ops pk).localOps ∧ pk ≤ (LLL.tailLoop B n A U ops pk).peak := by
  induction n generalizing A U ops pk with
  | zero => exact ⟨Nat.le_succ _,le_rfl⟩
  | succ n ih =>
    let C := reduceSuffix A 0
    let V := LLL.updated A U
    let w := LLL.chargeWidth B A C V
    rcases opt : badPair C with _|⟨i,j⟩
    · simp only [LLL.tailLoop,show badPair (reduceSuffix A 0)=none from opt]
      exact ⟨Nat.le_add_right ..,le_max_left ..⟩
    · simp only [LLL.tailLoop,show badPair (reduceSuffix A 0)=some (i,j) from opt]
      obtain ⟨a,b⟩ := ih (LLL.swap C i j) (LLL.swap V i j) (ops+arithmeticFee w) (max pk w)
      exact ⟨(Nat.le_add_right ..).trans a,(le_max_left ..).trans b⟩

theorem visit_debit {m d f A U ops pk} {B : Mat m d} (h : Kern2.Visit B (f+1) A U ops pk) :
    let W := LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)
    ops+arithmeticFee W ≤ (lll B).localOps ∧ max pk W ≤ (lll B).peak := by
  intro W
  rw [←(physical_visit h).2.2]
  rcases opt : badPair (reduceSuffix A 0) with _|⟨i,j⟩
  · simp only [LLL.tailLoop,opt]; exact ⟨le_rfl,le_rfl⟩
  · simp only [LLL.tailLoop,opt]; exact tail_ledger .. 

theorem visit_data {m d f A U ops pk} {B : Mat m d} (h : Kern2.Visit B f A U ops pk)
    {a : Input} (rank : FullColRank B) (hm : m ≤ scale a) (hd : d ≤ scale a)
    {e : ℕ} (wb : width B ≤ (scale a)^e) (degree : 2*(e+68)+54 ≤ 1536) :
    FullColRank A ∧ KernelWords a A 0 ∧
      width A ≤ (scale a)^(e+68) ∧ width (intMatrixRat U) ≤ (scale a)^(e+68) ∧
      width (reduceSuffix A 0) ≤ (scale a)^(e+68) ∧ width (intMatrixRat (LLL.updated A U)) ≤ (scale a)^(e+68) := by
  obtain ⟨rfl,math,_⟩ := physical_visit h
  have full := fullColRank_mul_intMatrix _ rank U (C5.Widths.visit_magnitude rank math).1
  have bound := C5.Widths.visit_powers (two a) B rank hm hd wb math
  exact ⟨full,kernel_of_power _ full hm hd bound.1 degree 0,bound⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
