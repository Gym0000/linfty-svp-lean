import LinftySVP.Layered.Impl.ReduceBasis.SlidePlanePayment
import LinftySVP.Layered.Impl.ReduceBasis.SlideGramCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideTransfer (linear)

theorem identityPaid (d dst : ℕ) (hi : 257<dst) :
    Paid (SlideMatrices.row.code (SlideMatrices.col.code (.seq SlideMatrices.outside
      (SlideMatrices.writeInteger true)))) (SlidePlane.region dst d d)
      (fun u => u 160=(d : ℤ) ∧ u 161=(d : ℤ) ∧ u 166=(dst : ℤ))
      (fun v => ∀ i j : Fin d, Rational.Pair v (dst+2*linear j i) ((1 : Change d) i j : ℚ)) (5+(5+(17+6)*d+6)*d) := by
  let l := SlideTransfer.colMap dst d d hi
  let P (u : Memory) := u 160=(d : ℤ) ∧ u 161=(d : ℤ) ∧ u 166=(dst : ℤ)
  let A : Mat d d := fun i j => ((1 : Change d) i j : ℚ)
  have keep {a b : Memory} (fr : SameOutside (SlidePlane.region dst d d) a b) (h : P a) : P b := by
    have free (i : ℕ) (lo : 160 ≤ i) (hi' : i≤166) : i∉SlidePlane.region dst d d := by
      simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
        Port.reg,show ctl=256 from rfl]; omega
    exact ⟨(fr _ (free _ (by decide) (by decide))).trans h.1,(fr _ (free _ (by decide) (by decide))).trans h.2.1,
      (fr _ (free _ (by decide) (by decide))).trans h.2.2⟩
  have go := SlidePlane.paintPaid l A P (.seq SlideMatrices.outside (SlideMatrices.writeInteger true)) 17 (by rfl) (fun f h => keep f h) (fun _ h => ⟨h.1,h.2.1⟩) (by
    intro i j
    let Q (u : Memory) := P u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ)
    have f := diagonal i j Q (fun _ h => h.2.1) (fun _ h => h.2.2) (by
      intro u z h
      refine ⟨keep (((SameOutside.refl scratch u).update (by decide) z).mono (scratch_in ..)) h.1,?_,?_⟩
      all_goals simp [Finsupp.update_apply,h.2.1,h.2.2])
    let R (m : Memory) := m 161=(d : ℤ) ∧ m 166=(dst : ℤ) ∧ m 180=(i.val : ℤ) ∧ m 178=(j.val : ℤ) ∧ m 142=(1 : Change d) i j
    have g : SlideSteps.Fragment SlideMatrices.outside (SlidePlane.writes (l.word i j)) Q R := by
      apply SlideCount.retain f (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      intro a b h fr val
      exact ⟨(fr 161 (by decide)).trans h.1.2.1,(fr 166 (by decide)).trans h.1.2.2,
        (fr 180 (by decide)).trans h.2.1,(fr 178 (by decide)).trans h.2.2,by simpa [Val,Matrix.one_apply] using val⟩
    exact g.seq (writePath dst true i j _ hi))
  exact go.widen (fun _ => id) (fun _ h => h.2) le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideEmbed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def identityArea (dst d : ℕ) := SlideDescriptors.bank ∪ Finset.Ico dst (dst+2*(d*d))
def identityFee (d : ℕ) := 9+(5+(5+(17+6)*d+6)*d)

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· slide_reads); (· intro i hi; simp [identityArea,SlideDescriptors.bank] at *; omega)))
theorem identityFrame (fp d dst : ℕ) (hf : 257<fp) (hd : 257<dst) :
    PaidRule (SlideMatrices.identity 1 10) (identityArea dst d)
      [reg 3 fp,field fp 1 d,field fp 10 dst] [change dst (1 : Change d)] (identityFee d) := by
  let cell : Text := .seq SlideMatrices.outside (SlideMatrices.writeInteger true)
  let t := SlideMatrices.row.code (SlideMatrices.col.code cell)
  have raw : PaidRule t (SlidePlane.region dst d d) [reg 160 d,reg 161 d,reg 166 dst] [change dst (1 : Change d)]
      (5+(5+(17+6)*d+6)*d) := by
    apply (SlideEmbed.identityPaid d dst hd).widen _ _ le_rfl
    · intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h; exact h
    · intro u h
      exact ⟨SlideWire.fromPairs _ _ _ (fun i j => h j i),trivial⟩
  rw [show identityFee d=3+(3+(3+((5+(5+(17+6)*d+6)*d)+0))) by unfold identityFee; omega]
  apply startPaid
  apply advancePaid (SlideStraightCost.paid (loadField fp 1 d 160 hf) (show SlideStraightCost.price (SlideWorkspace.get 1 160)=some 3 from rfl))
  · slide_read_sources
  · intro i hi; simp [identityArea,SlideDescriptors.bank] at *; omega
  stp advancePaid (SlideStraightCost.paid (loadField fp 1 d 161 hf) (show SlideStraightCost.price (SlideWorkspace.get 1 161)=some 3 from rfl))
  stp advancePaid (SlideStraightCost.paid (loadField fp 10 dst 166 hf) (show SlideStraightCost.price (SlideWorkspace.get 10 166)=some 3 from rfl))
  apply advancePaid raw
  · slide_reads
  · intro i hi
    simp [identityArea,SlideDescriptors.bank,SlidePlane.region,SlidePlane.locals,SlidePlane.table,
      SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,Port.reg,show ctl=256 from rfl] at *
    omega
  exact finishPaid (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
