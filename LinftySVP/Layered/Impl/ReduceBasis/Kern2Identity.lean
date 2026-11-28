import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support
import LinftySVP.Layered.Impl.ReduceBasis.SlideIdentityFrame

/-! The identity frame `SlideMatrices.identity 1 10` (`SlideGram.identityFrame`)
in the caller's public window, with the explicit count `SlideGram.identityFee`.
The `d × d` paint is `Kern.paintP` with the diagonal test `Kern.diagonalP`
and the integer store `Kern.writeP`. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known reg field change)

/-- The `d × d` identity paint: `d²` cells of 17 instructions. -/
def identityPaintSteps (d : ℕ) := 2+(d*((2+(d*(17+6)+3))+6)+3)

theorem identityPaintP (w : Window) (d dst : ℕ) (hi : 257<dst) (room : dst+2*(d*d) < w.hi) (dT : d < w.hi) :
    Top.PFrag w (SlideMatrices.row.code (SlideMatrices.col.code (.seq SlideMatrices.outside
      (SlideMatrices.writeInteger true)))) (SlidePlane.region dst d d)
      (fun u => u 160=(d : ℤ) ∧ u 161=(d : ℤ) ∧ u 166=(dst : ℤ))
      (fun v => ∀ i j : Fin d, Rational.Pair v (dst+2*SlideTransfer.linear j i) ((1 : Change d) i j : ℚ))
      (identityPaintSteps d) := by
  let l := SlideTransfer.colMap dst d d hi
  let P (u : Memory) := u 160=(d : ℤ) ∧ u 161=(d : ℤ) ∧ u 166=(dst : ℤ)
  have high : 256<w.hi := by omega
  have keep {a b : Memory} (fr : SameOutside (SlidePlane.region dst d d) a b) (h : P a) : P b := by
    have free (i : ℕ) (lo : 160 ≤ i) (hi' : i≤166) : i∉SlidePlane.region dst d d := by
      simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
        Port.reg,show ctl=256 from rfl]; omega
    exact ⟨(fr _ (free _ (by decide) (by decide))).trans h.1,(fr _ (free _ (by decide) (by decide))).trans h.2.1,
      (fr _ (free _ (by decide) (by decide))).trans h.2.2⟩
  have go := Kern.paintP w l (fun i j => ((1 : Change d) i j : ℚ)) P
    (.seq SlideMatrices.outside (SlideMatrices.writeInteger true)) 17 (fun fr h => keep fr h)
    (fun _ h => ⟨h.1,h.2.1⟩) high dT dT (by
    intro i j
    let Q (u : Memory) := P u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ)
    have f := Kern.diagonalP w i j Q (fun _ h => h.2.1) (fun _ h => h.2.2) (by
      intro u z h
      refine ⟨keep (((SameOutside.refl SlideEmbed.scratch u).update (by decide) z).mono
        (SlideEmbed.scratch_in ..)) h.1,?_,?_⟩
      all_goals simp [Finsupp.update_apply,h.2.1,h.2.2]) high dT.le
    have sub : SlideEmbed.scratch⊆SlidePlane.writes (l.word i j) :=
      fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    let R (m : Memory) := m 161=(d : ℤ) ∧ m 166=(dst : ℤ) ∧ m 180=(i.val : ℤ) ∧ m 178=(j.val : ℤ) ∧
      m 142=(1 : Change d) i j
    have g : Top.PFrag w SlideMatrices.outside (SlidePlane.writes (l.word i j)) Q R 9 := by
      apply Kern.retainP f sub
      intro a b h fr val
      exact ⟨(fr 161 (by decide)).trans h.1.2.1,(fr 166 (by decide)).trans h.1.2.2,
        (fr 180 (by decide)).trans h.2.1,(fr 178 (by decide)).trans h.2.2,
        by simpa [SlideEmbed.Val,Matrix.one_apply] using val⟩
    have wone : bits ((1 : Change d) i j) ≤ (w.env 0).width := by
      apply Kern.bits_twice
      by_cases e : i=j <;> simp [Matrix.one_apply,e] <;> omega
    exact (g.seq (Kern.writeP w dst i j ((1 : Change d) i j) hi room wone)).fee (by norm_num))
  exact go.weaken (fun _ h => h) (fun _ _ _ _ h => h.2) (fun _ h => h) le_rfl

/-- Three frame loads and the paint. -/
def identitySteps (d : ℕ) := 3+(3+(3+(identityPaintSteps d+0)))

theorem identitySteps_eq (d : ℕ) : identitySteps d=SlideGram.identityFee d := by
  unfold identitySteps identityPaintSteps SlideGram.identityFee; ring

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_reads); (· intro i hi; simp [SlideGram.identityArea,SlideDescriptors.bank] at *; omega)))
/-- `SlideGram.identityFrame` in the public window: same code, area,
inputs and outputs, explicit count `identitySteps d = identityFee d`. -/
theorem identityFrameP (w : Window) (fp d dst : ℕ) (hf : 257<fp) (hd : 257<dst) (frame : fp+10 < w.hi)
    (room : dst+2*(d*d) < w.hi) (dT : d < w.hi) :
    Top.PRule w (SlideMatrices.identity 1 10) (SlideGram.identityArea dst d)
      [reg 3 fp,field fp 1 d,field fp 10 dst] [change dst (1 : Change d)] (SlideGram.identityFee d) := by
  let t := SlideMatrices.row.code (SlideMatrices.col.code (.seq SlideMatrices.outside (SlideMatrices.writeInteger true)))
  have raw : Top.PRule w t (SlidePlane.region dst d d) [reg 160 d,reg 161 d,reg 166 dst]
      [change dst (1 : Change d)] (identityPaintSteps d) := by
    apply (identityPaintP w d dst hd room dT).weaken _ _ (fun _ h => h) le_rfl
    · intro u h; simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
      exact h
    · intro _ v _ _ h
      exact ⟨SlideWire.fromPairs _ _ _ (fun i j => h j i),trivial⟩
  rw [← identitySteps_eq]
  apply Top.beginP
  apply Top.advanceP (Top.loadP w fp 1 d 160 hf (by omega) dT)
  · slide_read_sources
  · intro i hi; simp [SlideGram.identityArea,SlideDescriptors.bank] at *; omega
  adv (Top.loadP w fp 1 d 161 hf (by omega) dT)
  adv (Top.loadP w fp 10 dst 166 hf (by omega) (by omega))
  apply Top.advanceP raw
  · slide_reads
  · intro i hi
    simp [SlideGram.identityArea,SlideDescriptors.bank,SlidePlane.region,SlidePlane.locals,SlidePlane.table,
      SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,Port.reg,show ctl=256 from rfl] at *
    omega
  exact Top.finishP (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
