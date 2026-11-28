import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def matrixArgs {m d} (A : Mat m d) (p : ℕ) := literals++[reg 160 m,reg 161 d,reg 164 p,reg 162 (2*d),basis p A]
def rowArgs {m d} (A : Mat m d) (p : ℕ) (i : Fin m) := reg 58 i.val::reg 67 3::matrixArgs A p
def matrixCell := seqs [MV.basisCell 63 58 61,MV.bitLength 63 65,MV.bitLength 64 66,Layered.block matrixAdd]

macro "slide_digit_bounds" : tactic => `(tactic|
 (simp only [MV.widthWrites,MV.widthRowWrites,MV.widthCellWrites,MV.digitWrites,MV.pairWrites,MV.integerScratch,
    MV.locals,MV.cursors,SlideMeasure.bitsWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc,Finset.mem_sdiff,show ctl=256 from rfl] at * <;> omega))
macro "slide_digit_reads" : tactic => `(tactic|
 (slide_read_sources; all_goals first
   | (apply (park_scalar ..).mpr; slide_digit_bounds)
   | (apply park_plane; intro _ _ _; slide_digit_bounds)
   | (apply parkCoeff; intro _ _ _; slide_digit_bounds)))
macro "slide_digit_step " t:term : tactic => `(tactic| (apply $t; (· slide_digit_reads); (· decide)))

theorem matrixCellRule {m d} (A : Mat m d) (p : ℕ) (hp : 257<p) (i : Fin m) (j : Fin d) (c : ℤ) :
    Rule matrixCell MV.widthCellWrites (scalar 152 c::reg 61 j.val::rowArgs A p i)
      [scalar 152 (c+MV.cellBill (A i j))] := by
  let q := A i j
  apply beginRule
  slide_digit_step advance (matrixRead A p hp i j)
  slide_digit_step advance (bitsRegs 63 65 q.num)
  slide_digit_step advance (bitsRegs 64 66 (q.den : ℤ))
  slide_digit_step advance (matrixDigits q c)
  exact finishRule (by slide_digit_reads)

theorem measureRow {m d} (A : Mat m d) (p : ℕ) (hp : 257<p) (i : Fin m) (c : ℤ) :
    Rule (MV.times 61 62 MV.rank matrixCell) MV.widthRowWrites
      (scalar 152 c::rowArgs A p i) [scalar 152 (c+∑ j, MV.cellBill (A i j))] := by
  let common := rowArgs A p i
  let f := fun j => MV.cellBill (A i j)
  let val := fun k => c+LLL.prefSum f k
  have safe {D : Finset ℕ} (sc : D=MV.cursors 61 62 ∨ D=MV.widthCellWrites) : Safe D common := by
    rcases sc with rfl|rfl
    all_goals simp only [common,rowArgs,matrixArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide) | (apply park_plane; intro _ _ _; slide_digit_bounds)
  have run := timesAccum 61 62 MV.rank 152 matrixCell d val common MV.widthCellWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,rowArgs,matrixArgs,literals,MV.rank]) (by simp [common,rowArgs,matrixArgs,literals])
    (by simp [common,rowArgs,matrixArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro j
      rw [show val (j.val+1)=val j.val+MV.cellBill (A i j) by
        simp [val,LLL.sum_step,f,add_assoc]]
      exact matrixCellRule A p hp i j (val j.val))
  simpa only [val,LLL.sum_zero,add_zero,LLL.sum_full,f,common,MV.widthRowWrites,show (152 : R).val=152 from rfl] using run

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
