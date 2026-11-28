import LinftySVP.Layered.Impl.ReduceBasis.TopFillMeters
import LinftySVP.Layered.Impl.ReduceBasis.TopFillCharge
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory
set_option maxRecDepth 6000

theorem fillWidthSumP (w : Window) (x y : ℕ) (high : 256<w.hi)
    (hx : x.size ≤ (w.env 0).width) (hy : y.size ≤ (w.env 0).width) :
    PRule w (op (.add 154 152 139)) {154} [reg 152 x,reg 139 y] [reg 154 (x+y)] 1 := by
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  refine ⟨_,1,Steps.atom (.add 154 152 139) (by simp [Named.Op.lower]) ?_,le_rfl,?_,?_⟩
  · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2]
    (repeat' apply And.intro) <;> first | exact hx | exact hy | window_close
  · simpa [Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton u 154 (u 152+u 139)
  · simp [known_cons,reg,scalar_holds,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]

theorem fillQueryMeterRuleP (w : Window) {m d} (B : Mat m d) (z : Coeff d) (p dst pk : ℕ)
    (hp : 257<p) (hd : 257<dst) (last : p+2*(m*d) ≤ w.hi) (zlast : dst+d ≤ w.hi)
    (mb : m<w.hi) (db : d<w.hi)
    (wb : (width B).size ≤ (w.env 0).width) (wz : (zwidth z).size ≤ (w.env 0).width)
    (ws : (width B+zwidth z).size ≤ (w.env 0).width)
    (wf : (arithmeticFee (width B+zwidth z)).size ≤ (w.env 0).width) (wp : pk.size ≤ (w.env 0).width)
    (words : ∀ i j, bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width)
    (vector : ∀ i, bits (z i) ≤ (w.env 0).width) :
    PRule w SlideQuery.chargeCode SlideQuery.chargeCells
      [reg 44 0,reg 45 1,reg 46 2,reg 160 m,reg 161 d,reg 164 p,reg 162 (2*d),basis p B,
        reg 170 dst,SlideMemory.coeff dst z,reg 216 0,reg 217 pk]
      [reg 216 (arithmeticFee (width B+zwidth z)),reg 217 (max pk (width B+zwidth z))]
      (queryMeterFee B z) := by
  apply beginP
  apply advanceP (fillMatrixMeterP w B p hp last mb db wb words)
  · slide_digit_reads
  · exact Finset.subset_union_left.trans Finset.subset_union_left |>.trans Finset.subset_union_left
  apply advanceP (fillVectorMeterP w z dst hd zlast wz vector)
  · slide_digit_reads
  · exact Finset.subset_union_right.trans Finset.subset_union_left |>.trans Finset.subset_union_left
  apply advanceP (fillWidthSumP w (width B) (zwidth z) (by omega) wb wz)
  · slide_digit_reads
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply lastP (fillChargeP w (width B+zwidth z) pk (by omega) ws wp wf)
  · slide_digit_reads
  · exact Finset.subset_union_right
  · slide_digit_reads

theorem fillQueryMeterP (w : Window) {m d} (B : Mat m d) (z : Coeff d) (rp dst p ops pk : ℕ)
    (r : SlideQuery.Room rp dst p d) (last : p+2*(m*d) ≤ w.hi) (mb : m<w.hi) (db : d<w.hi)
    (wb : (width B).size ≤ (w.env 0).width) (wz : (zwidth z).size ≤ (w.env 0).width)
    (ws : (width B+zwidth z).size ≤ (w.env 0).width)
    (wf : (arithmeticFee (width B+zwidth z)).size ≤ (w.env 0).width) (wp : pk.size ≤ (w.env 0).width)
    (words : ∀ i j, bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width)
    (vector : ∀ i, bits (z i) ≤ (w.env 0).width) :
    PFrag w SlideQuery.chargeCode SlideQuery.chargeCells (SlideQuery.Ready B z rp dst p ops pk)
      (fun v => SlideQuery.Params v rp dst p m d ∧ v 218=(ops : ℤ) ∧
        MV.Ledger v (arithmeticFee (width B+zwidth z)) (max pk (width B+zwidth z))) (queryMeterFee B z) := by
  have rh := r.above; have gap := r.desc; have ez := r.output
  apply (fillQueryMeterRuleP w B z p dst pk (by omega) (by omega) last (by omega) mb db wb wz ws wf wp
    words vector).weaken
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds,basis_holds]
    have data : SlideInstall.Data z dst u := by
      rcases h.answer with ⟨zero,_⟩|⟨_,v⟩; omega; exact v
    refine ⟨h.literals.1,h.literals.2.1,h.literals.2.2,h.basis.height,h.basis.columns,h.basis.first,h.basis.pitch,
      SlideWire.fromPairs _ _ _ ?_,h.result,data,h.ledger.1,h.ledger.2⟩
    intro i j
    have cell := h.basis.cell i j
    rw [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring] at cell
    exact cell
  · intro u v h fr out
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at out
    exact ⟨⟨(fr 3 (by decide)).trans h.params.desc,(fr 4 (by decide)).trans h.params.answer,
      (fr 5 (by decide)).trans h.params.src,(fr 6 (by decide)).trans h.params.rows,
      (fr 7 (by decide)).trans h.params.rank⟩,(fr 218 (by decide)).trans h.work,⟨out.1,out.2⟩⟩
  · exact fun _ h => h
  · exact le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
