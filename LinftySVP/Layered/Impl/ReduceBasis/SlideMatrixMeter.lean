import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterRow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 6000
local notation "Bank" => SlideDescriptors.bank

def shapeOps : Ops := [.add 152 65 66,.add 152 152 152,.add 152 152 160,.add 152 152 161,.const 67 3,.add 152 152 67]

theorem shapeMeter (m d : ℕ) : Rule (Layered.block shapeOps) {152,67}
    [reg 65 m.size,reg 66 d.size,reg 160 m,reg 161 d] [scalar 152 (LLL.shape m d : ℤ),reg 67 3] := by
  apply Fragment.uniformBlock (det := by simp [shapeOps,Named.Op.lower])
  · intro u v h g; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h g
    simp [shapeOps,blockBudget,atomBudget,memoryAddresses,operands,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2,g.1,g.2.1,g.2.2.1,g.2.2.2]
  · intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h ⊢
    refine ⟨evalBlock_frame (by simp [shapeOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [shapeOps,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2,LLL.shape]; ring

private theorem rowsRun {m d} (A : Mat m d) (p : ℕ) (hp : 257<p) :
    let common := reg 67 3::matrixArgs A p
    Rule (MV.times 58 59 MV.rows (MV.times 61 62 MV.rank matrixCell)) (MV.cursors 58 59 ∪ MV.widthRowWrites)
      (scalar 152 (LLL.shape m d : ℤ)::common) [reg 152 (width A)] := by
  intro common
  let f (i : Fin m) := ∑ j,cellBill (A i j)
  let val (k : ℕ) := (LLL.shape m d : ℤ)+LLL.prefSum f k
  have safe {D : Finset ℕ} (eq : D=MV.cursors 58 59 ∨ D=MV.widthRowWrites) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,matrixArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide) | (apply park_plane; intro _ _ _; slide_digit_bounds)
  have run := timesAccum 58 59 MV.rows 152 _ m val common MV.widthRowWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,matrixArgs,literals,MV.rows]) (by simp [common,matrixArgs,literals])
    (by simp [common,matrixArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro i
      rw [show val (i.val+1)=val i.val+f i by simp [val,LLL.sum_step,add_assoc]]
      exact measureRow A p hp i (val i.val))
  have value : val m=(width A : ℤ) := by simpa [val,f] using (MV.width_formula A).symm
  rw [value] at run
  simpa only [val,LLL.sum_zero,add_zero,reg,show (152 : R).val=152 from rfl] using run

/-- The rectangular basis meter admits a budget before any completion of its
sparse input or pricing window is chosen. -/
theorem matrixMeter {m d} (A : Mat m d) (p : ℕ) (hp : 257<p) :
    Rule MV.basisWidth Bank (matrixArgs A p) [reg 152 (width A)] := by
  apply beginRule
  slide_digit_step advance (bitsNat 160 65 m)
  slide_digit_step advance (bitsNat 161 66 d)
  slide_digit_step advance (shapeMeter m d)
  slide_digit_step advance (rowsRun A p hp)
  exact finishRule (by slide_digit_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
