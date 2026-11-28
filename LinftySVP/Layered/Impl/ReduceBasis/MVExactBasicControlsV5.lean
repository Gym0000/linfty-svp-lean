import LinftySVP.Layered.Impl.ReduceBasis.MVExactScalarBankV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactLargeVisitV5
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionBankStepV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionProgram

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps RegisterBounds
open ArrayAudit (facts)
open ConditionBank (virtual Aligned number)

def KeepsControls (t : Text) (P : Memory → Prop) : Prop :=
  ∀ {w u v k}, P u → Steps w t u v k → ∀ i∈holes, v i=u i

private def basicEntry : Facts :=
  ⟨2^160 ||| 2^161 ||| 2^162 ||| 2^164 ||| 2^168,2^164 ||| 2^168,2^164 ||| 2^168,0⟩
private def frontTree : Lookup := eval% lookupFor (numericInstructions Mapped.basicFront) basicEntry
private def frontCount : ℕ := eval% (numericInstructions Mapped.basicFront).length+1
private theorem frontCheck : lookupCheck frontTree frontCount holesMask 0 (numericInstructions Mapped.basicFront)=true := by decide +kernel

private theorem frame_of_table {t P} (tree : Lookup) (n : ℕ)
    (ok : lookupCheck tree n holesMask 0 (numericInstructions t)=true) (entry : ∀ u, P u → (tree.read n 0).Holds u) :
    KeepsControls t P := by
  intro w u v k h st i hi
  exact steps_frame st ((lookup_correct ..).trans ok) ((Lookup.at_table ..) ▸ entry u h) (hole_bit hi).1 (hole_bit hi).2

theorem basic_entry_holds {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    ∀ u, Represents (facts (Rank.seed p B)) u → basicEntry.Holds u := by
  intro u h
  obtain ⟨mat,arena⟩ := Rank.seeded p hp B h
  have vals := And.intro mat.height (And.intro mat.columns (And.intro mat.pitch mat.first))
  change u 160=(m:ℤ) ∧ u 161=(d:ℤ) ∧ u 162=((2*d:ℕ):ℤ) ∧ u 164=(p:ℤ) at vals
  obtain ⟨rows,rank,stride,base⟩ := vals
  change u 168=((p+2*m*d:ℕ):ℤ) at arena
  have prodNonneg : 0 ≤ 2*(m:ℤ)*d := by positivity
  intro i _ k hit
  cases k <;> simp only [Facts.get,Facts.mask,basicEntry,Nat.testBit_or,Nat.testBit_two_pow,
    Nat.zero_testBit,Bool.or_eq_true,decide_eq_true_eq] at hit
  · rcases hit with (((rfl|rfl)|rfl)|rfl)|rfl <;> simp [Bound.holds,rows,rank,stride,base,arena] <;> omega
  · rcases hit with rfl|rfl <;> simp [Bound.holds,base,arena] <;> omega
  · rcases hit with rfl|rfl <;> simp [Bound.holds,base,arena] <;> omega
  · contradiction

theorem basic_front_controls {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    KeepsControls Mapped.basicFront (Represents (facts (Rank.seed p B))) :=
  frame_of_table frontTree frontCount frontCheck (basic_entry_holds B p hp)

private def finishEntry : Facts :=
  ⟨2^161 ||| 2^44 ||| 2^45 ||| 2^255,2^45 ||| 2^255,2^255,2^44 ||| 2^45⟩
private def finishTree : Lookup := eval% lookupFor (numericInstructions UniformMappedTail.code) finishEntry
private def finishCount : ℕ := eval% (numericInstructions UniformMappedTail.code).length+1
private theorem finishCheck : lookupCheck finishTree finishCount holesMask 0 (numericInstructions UniformMappedTail.code)=true := by decide +kernel

theorem mapped_finish_controls {m d} (B : Mat m d) (s : Run (Change d)) (fp up dir n limit : ℕ) (hp : 257<fp) :
    KeepsControls UniformMappedTail.code (UniformMappedTail.Input B s fp up dir n limit) := by
  apply frame_of_table finishTree finishCount finishCheck
  intro u h
  change finishEntry.Holds u
  have ptr := h.1.saved.origin
  have lit := h.1.lit
  intro i _ k hit
  cases k <;> simp only [Facts.get,Facts.mask,finishEntry,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq] at hit
  · rcases hit with ((rfl|rfl)|rfl)|rfl <;> simp [Bound.holds,(h.1.dim),ptr,lit.1,lit.2.1]
  · rcases hit with rfl|rfl <;> simp [Bound.holds,ptr,lit.2.1] <;> omega
  · subst i; simp [Bound.holds,ptr]; omega
  · rcases hit with rfl|rfl <;> simp [Bound.holds,lit.1,lit.2.1]

theorem basic_controls_of_prepared {R} (tail : UniformPreparedSpec.Endpoint R) {m d} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (pick : let q := Mapped.frame p m d
            let up := LLL.uBase (BasicPreparation.scratch p m d) m d
            KeepsControls Pick.prepared (PreparedInput B (lll B) q up 0 0)) :
    KeepsControls Mapped.basicCode (Represents (facts (Rank.seed p B))) := by
  let q := Mapped.frame p m d
  let up := LLL.uBase (BasicPreparation.scratch p m d) m d
  let limit := preparedPointerLimit q (applyChange B (lll B).out)
  have room := Mapped.basicRoom p m d hp
  have high : 257<q := by have := room.uHigh; have := room.changeEnd; omega
  have kernel := tail B (lll B) q up 0 0 room.uHigh room.changeEnd
  let b := R.atFrame B (lll B) q
  obtain ⟨a,first⟩ := Mapped.basic_front_paid B p hp
  obtain ⟨c,last⟩ := UniformMappedTail.fragment B (lll B) q up 0 0 limit room.uHigh room.changeEnd
  let w₀ := (a.join (b.join c)).window
  obtain ⟨af,bf,cf⟩ := Budget.fits_join.mp (a.join (b.join c)).fits_window |>.imp_right Budget.fits_join.mp
  intro w u v j h st i hit
  obtain ⟨x,k,start,_,_,ready⟩ := first w₀ af u h
  obtain ⟨y,n,prep,_,_,borrow⟩ := kernel.run w₀ bf x ready
  obtain ⟨z,t,back,_,_,_⟩ := last w₀ cf y borrow
  have eq : Grid.Link.Equiv (.seq Mapped.basicFront (.seq Pick.prepared UniformMappedTail.code)) Mapped.basicCode :=
    SlideOracleV2.basic_regroup
  obtain rfl : v=z := uniqueMemory st (Grid.Link.steps eq (start.seq (prep.seq back)))
  exact (mapped_finish_controls B (lll B) q up 0 0 limit high borrow back i hit).trans
    ((pick ready prep i hit).trans (basic_front_controls B p hp h start i hit))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
