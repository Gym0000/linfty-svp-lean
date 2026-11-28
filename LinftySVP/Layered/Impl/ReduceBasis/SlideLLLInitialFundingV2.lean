import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLStartChargesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 Kern SlideArrayCost LLL Preprocessing FasterSVP.GDD26

theorem kernelSteps_le {t s u} (f : Nonempty (Path t s u)) {fee : ℕ} (h : Within t s u fee) :
    kernelSteps f ≤ fee := by
  obtain ⟨paid,bound⟩ := h
  apply (SlideBudget.actual_le_iff (SlideArrayCost.fragment (Classical.choice f)) _).mpr
  intro m pre w v j st
  obtain ⟨_,k,go,cost,_,_⟩ := paid.run paid.budget.window m paid.budget.fits_window pre
  exact (SlideFuel.count_unique st go).le.trans (cost.trans bound)

theorem dimCharge {m d} (B : Mat m d) :
    5*(m*d)+m+d+2*(m.size+d.size)+3 ≤ C5.width B := by
  have each (r : Fin m) (j : Fin d) : 5 ≤ (encRat (B r j)).length := by
    have hd := Nat.size_pos.mpr (B r j).den_pos; rw [Encoding.encRat_length]; omega
  have cells := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => each r j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cells
  rw [C5.width,Encoding.size_eq_sum]
  simp only [encNat_length,←Nat.size_eq_bits_len]
  nlinarith

private def startBound (m d s : ℕ) :=
  Kern.gramSteps m d (1024*(s+2)^2) +
  (SlideVolume.denSteps m d+(1+(potentialFee d (6*s*d*d+(6*s*d+2*s+2)+2)+(10+((13+5*s)+4))))+
  ((32+5*(m+d))+(5+((5+((51+10*s)+6)*d)+6)*m)+(4+(12+tableFee d d 18))))

private theorem start_le {m d} (B : Mat m d) {s a b} (hh : initialWidth B ≤ s) (hm : m ≤ a) (hd : d ≤ b) :
    startFee B ≤ startBound a b s := by
  have wb : C5.width B ≤ s := by unfold initialWidth at hh; omega
  have pot : bits (lllPotential (denominator B) B).num ≤ s := by
    change (lllPotential (denominator B) B).num.natAbs.size ≤ s; unfold initialWidth at hh; omega
  have ms := (Nat.size_le.mpr (Nat.lt_two_pow_self : m < 2^m)).trans hm
  have ds := (Nat.size_le.mpr (Nat.lt_two_pow_self : d < 2^d)).trans hd
  simp only [startFee,startBound,SlideGramSize.gramWidth,widthFee,fuelFee,SlideVolume.denSteps,
    potentialFee,potentialStepFee,potentialWidth,SlideVolume.volumeWidth,tableFee,Kern.gramSteps,Kern.columnSteps,
    Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  simp only [Nat.add_assoc] 
  gcongr <;> assumption

private theorem startFits (s : ℕ) (large : 12 ≤ s) : startBound s s s+31 ≤ arithmeticFee s := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le large
  simp only [startBound,SlideVolume.denSteps,potentialFee,potentialStepFee,tableFee,Kern.gramSteps,Kern.columnSteps,
    Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,arithmeticFee]
  ring_nf; omega

private theorem startEmpty (s : ℕ) : startBound s 0 s+31 ≤ arithmeticFee s := by
  simp only [startBound,SlideVolume.denSteps,potentialFee,potentialStepFee,tableFee,Kern.gramSteps,Kern.columnSteps,
    Kern.projSteps,Kern.axpySteps,Kern.coefSteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,arithmeticFee]
  ring_nf; omega

theorem initialFunded {m d p} (hp : 257<p) (B : Mat m d) (full : FullColRank B) :
    kernelSteps (startPath hp (fun _ => none) B) ≤ arithmeticFee (initialWidth B)-31 := by
  let s := initialWidth B
  have cap := kernelSteps_le (startPath hp (fun _ => none) B) (startPaid hp _ B full)
  have dim := dimCharge B
  have le : C5.width B ≤ s := Nat.le_add_right ..
  have ms : m ≤ s := by omega
  have ds : d ≤ s := by omega
  apply Nat.le_sub_of_add_le
  apply (Nat.add_le_add_right cap 31).trans
  by_cases zero : d=0
  · exact (Nat.add_le_add_right (start_le B (s := s) le_rfl ms zero.le) _).trans (startEmpty s)
  · have nd : d ≤ m := by simpa only [Module.finrank_pi,Fintype.card_fin] using full.fintype_card_le_finrank
    have pos : 0 < m := by omega
    have ms' := Nat.size_pos.mpr pos
    have ds' := Nat.size_pos.mpr (Nat.pos_of_ne_zero zero)
    have prod : 1 ≤ m*d := Nat.mul_pos pos (Nat.pos_of_ne_zero zero)
    exact (Nat.add_le_add_right (start_le B (s := s) le_rfl ms ds) _).trans (startFits s (by omega))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
