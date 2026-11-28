import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxProbeDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxPartsDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit ArrayKernel C5

/-- The same neighbor occurrence pays for coefficient addition, parity, both
possible scores, all stored comparisons, and the actual table replacement. -/
theorem body_debit {m d B t x y bound A p s tp xp yp dp tb a}
    (h : @Input m d B t x y bound A p s tp xp yp dp tb a) (ops pk : ℕ) (ledger : Ledger a ops pk) :
    4*(16+Executed.count body a) ≤ (C5.relax B t x bound A y).work := by
  let z := x+y
  let j := C5.parity z
  let v := C5.score B t z
  obtain ⟨b,c,e,u,trial,inspect,charge,write,⟨hb,index,qval⟩,hc,⟨he,vec,decision,q'⟩,_,_,_⟩ :=
    body_stages h ops pk ledger
  have tail : Physical (seqs [commitCode]) e u := write.seq (Physical.skip _)
  have billTail := Physical.append (xs := billParts) (ys := [commitCode]) charge tail
  have decTail := Physical.append (xs := decisionParts) (ys := billParts++[commitCode]) inspect billTail
  let K := price B t x y A
  have wb : C5.width B≤K := by dsimp [K,price]; omega
  have wt : pwidth t≤K := by dsimp [K,price]; omega
  have wx : zwidth x≤K := by dsimp [K,price]; omega
  have wy : zwidth y≤K := by dsimp [K,price]; omega
  have wz : zwidth (x+y)≤K := (zwidth_add x y).trans (by dsimp [K,price]; omega)
  have wo : priorWidth A[j]?.join≤K := by dsimp [K,price,j,z]; omega
  have trialBound := trial_count h K wb wt wz
  have probe := decision_count hb.prices tb A j v hb.cells hb.tablePtr hb.capacity index qval K wb wt wo
  have fee := bill_count hc
  have commit := commit_count he z vec decision q'
  have raw : Executed.count body a ≤ (17+25*d+scoreTime m d K)+(17+SlideMemory.vectorFee d K+scoreTime m d K)+
      (15+SlideMemory.vectorFee d (zwidth x)+SlideMemory.vectorFee d (zwidth y))+(14+11*d) := by
    change Executed.count (seqs (trialParts++(decisionParts++(billParts++[commitCode])))) a ≤ _
    rw [Executed.append_count (xs := trialParts) (ys := decisionParts++(billParts++[commitCode])) trial decTail,
      Executed.append_count (xs := decisionParts) (ys := billParts++[commitCode]) inspect billTail,
      Executed.append_single_count (xs := billParts) charge write]
    omega
  have coerc (z : ℕ) (hz : z≤K) : SlideMemory.vectorFee d z≤SlideMemory.vectorFee d (2*K) := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr; omega
  have v₁ := coerc _ wx
  have v₂ := coerc _ wy
  have v₃ := coerc K le_rfl
  have sc := scoreTime_mono (m := m) (d := d) (show K≤2*K by omega)
  have cap := two_scores_debit m d K (by unfold C5.width at wb; omega) (by unfold C5.width at wb; omega)
    (by dsimp [K,price,C5.width,zwidth,pwidth]; omega)
  rw [model_eq]; change 4*(16+Executed.count body a)≤arithmeticFee K
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
