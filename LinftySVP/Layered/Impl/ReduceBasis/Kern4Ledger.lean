import LinftySVP.Layered.Impl.ReduceBasis.Kern4Linear
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Bounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open private C5.denominator_le_bits from LinftySVP.Layered.Proofs.C5.Cost
open private ShortPage.tail_ledger from LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLVisit

/-- A polynomial bound on the numerical work is used only for the length
of the ledger word. The charged work in the program rule is still exact. -/
theorem workWord_linear {m d} (B : Mat m d) (rank : FullColRank B) :
    ((lll B).work+1).size ≤ 224*(width B+2) := by
  let s := width B
  let b := 160+s*224
  have work := C5.lll_bits_work_explicit B rank
  have high : (lll B).work ≤ 2^b := calc
    _ ≤ 51216629475208522332170872770886202304171*s^224 := by dsimp only [s]; omega
    _ ≤ 2^160*((2:ℕ)^s)^224 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = _ := by dsimp only [b]; rw [pow_add,pow_mul]
  have word : ((lll B).work+1).size ≤ b+2 := by
    apply Nat.size_le.mpr
    rw [show b+2=(b+1)+1 by omega,pow_succ,pow_succ]
    have pos : 0 < 2^b := by positivity
    omega
  dsimp only [b,s] at word
  omega

/-- All initial operands, including the fuel word, from the true arena
bound and a dimension-squared, width-linear word allowance. -/
theorem startWidths₃_linear {T X p m d} (B : Mat m d) (rank : FullColRank B)
    (room : Kern3.addressTop p m d ≤ T) (addr : T.size ≤ X)
    (wide : 2565*(m+d+2)^2*(width B+2) ≤ X) :
    StartWidths₃ T X p m d (ShortPage.gramData B) B := by
  obtain ⟨gram,wd⟩ := initial_gram_linear B rank wide
  have pot : 2*SlideLLL.potentialWidth B+1 ≤ X := by
    apply le_trans _ wide
    unfold SlideLLL.potentialWidth SlideVolume.volumeWidth
    ring_nf
    omega
  have fuel : LLL.initialFuel B ≤ 2565*(m+d+2)^2*(width B+2) := by
    apply (C5.Widths.fuel_explicit B rank).trans
    ring_nf
    omega
  have den : (denominator B).size ≤ width B := Nat.size_le.mpr
    ((C5.denominator_le_bits B).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold C5.width; omega)))
  have cost := (workWord_linear B rank).trans (le_trans (by ring_nf; omega) wide)
  have ledger := ShortPage.tail_ledger B (LLL.initialFuel B) B 1 (arithmeticFee (LLL.initialWidth B)) (LLL.initialWidth B)
  rw [LLL.fromBasis_eq] at ledger
  have loc : (lll B).localOps ≤ (lll B).work := Nat.le_add_right ..
  have peak : (lll B).peak ≤ (lll B).work := Top.FillPeak.lllGood B
  refine ⟨⟨room,addr,Kern3.rows_le_top room,gram,wd,?_,Kern3.potentialWidths_of_rank B rank,pot,?_,?_⟩,?_⟩
  · exact den.trans ((by ring_nf; omega : width B ≤ 2565*(m+d+2)^2*(width B+2)).trans wide)
  · exact (Nat.size_le_size (show LLL.initialWidth B ≤ (lll B).work+1 by omega)).trans cost
  · exact (Nat.size_le_size (show 1+arithmeticFee (LLL.initialWidth B) ≤ (lll B).work+1 by omega)).trans cost
  · exact (Nat.size_le.mpr Nat.lt_two_pow_self : (LLL.initialFuel B).size ≤ LLL.initialFuel B).trans (fuel.trans wide)

theorem startWidths₂_linear {T X p m d} (B : Mat m d) (rank : FullColRank B)
    (room : Kern3.addressTop p m d ≤ T) (addr : T.size ≤ X) (fuel : LLL.initialFuel B ≤ T)
    (wide : 2565*(m+d+2)^2*(width B+2) ≤ X) :
    StartWidths₂ T X p m d (ShortPage.gramData B) B :=
  ⟨(startWidths₃_linear B rank room addr wide).toStartOperands,fuel⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
