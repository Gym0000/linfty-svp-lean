import LinftySVP.Layered.Impl.ReduceBasis.MVExactPublicKernelsV4
import LinftySVP.Layered.Impl.ReduceBasis.KernDual
import LinftySVP.Layered.Impl.ReduceBasis.SlideProjectionFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory RegisterBounds
open ConditionBank (code)
open FasterSVP.GDD26 (FullColRank)

private def projectionEntry : Facts :=
  {matrixEntry with nonneg := matrixEntry.nonneg ||| 2^182 ||| 2^183}

private def blockTree : Lookup := eval% lookupFor (numericInstructions SlideBlock.arrayCode) projectionEntry
private def blockCount : ℕ := eval% (numericInstructions SlideBlock.arrayCode).length+1
private theorem blockChecked : lookupCheck blockTree blockCount holesMask 0 (numericInstructions SlideBlock.arrayCode)=true := by
  decide +kernel

private theorem projection_holds {m d start len p : ℕ} (hp : 257<p) {u : Memory}
    (hm : u 160=(m:ℤ)) (hd : u 161=(d:ℤ)) (base : u 164=(p:ℤ))
    (hs : u 182=(start:ℤ)) (hl : u 183=(len:ℤ)) : projectionEntry.Holds u := by
  have basic := matrix_holds hp hm hd base
  intro i bound k hit
  cases k with
  | nonneg =>
    simp only [Facts.get,Facts.mask,projectionEntry,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with (h|rfl)|rfl
    · exact basic i bound .nonneg h
    · simp [Bound.holds,hs]
    · simp [Bound.holds,hl]
  | positive => exact basic i bound .positive hit
  | address => exact basic i bound .address hit
  | atMostOne => exact basic i bound .atMostOne hit

private theorem protectP {t D P Q fee} {w : Window} (tree : Lookup) (n : ℕ)
    (check : lookupCheck tree n holesMask 0 (numericInstructions t)=true)
    (initial : ∀ u, P u → (tree.read n 0).Holds u)
    (run : Top.PFrag w t D P Q fee) : Top.PFrag w t (D \ holes) P Q fee := by
  intro u h
  obtain ⟨v,j,st,bill,fr,out⟩ := run u h
  have pass := (lookup_correct tree n holesMask 0 (numericInstructions t)).trans check
  refine ⟨v,j,st,bill,sharpen_bank_frame fr ?_,out⟩
  intro _ hi
  exact steps_frame st pass ((Lookup.at_table ..) ▸ initial u h) (hole_bit hi).1 (hole_bit hi).2

theorem block_bank_in (w : Window) {m d W} (B : Mat m d) (start len p : ℕ) (hp : 257<p)
    (wd : Kern.Widths m W (w.env 0).width) (gram : Kern.GramWidth B W)
    (lim : SlideBlock.limit p m d len ≤ w.hi) (range : start+len ≤ w.hi) (twice : 2*len ≤ w.hi) :
    Top.PRule w (code SlideBlock.arrayCode) (SlideBlock.owned p m d len \ holes)
      [reg 160 m,reg 161 d,reg 164 p,reg 182 start,reg 183 len,SlideMemory.basis p B]
      [reg 184 (SlideBlock.target p m d),SlideMemory.basis (SlideBlock.target p m d) (C5.block B start len)]
      (Kern.blockSteps m d len W) := by
  apply protectP blockTree blockCount blockChecked _ (Kern.blockRegsP w B start len p W hp wd gram lim range twice)
  intro u h
  change projectionEntry.Holds u
  exact projection_holds hp ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1)
    ((scalar_holds ..).mp h.2.2.1) ((scalar_holds ..).mp h.2.2.2.1) ((scalar_holds ..).mp h.2.2.2.2.1)

private def reverseProof : BankProof (SlideDual.code true false) where
  tree := eval% lookupFor (numericInstructions (SlideDual.code true false)) matrixEntry
  size := eval% (numericInstructions (SlideDual.code true false)).length+1
  tested := by decide +kernel
  entry := by rfl

private def returnProof : BankProof (SlideDual.code true true) where
  tree := eval% lookupFor (numericInstructions (SlideDual.code true true)) matrixEntry
  size := eval% (numericInstructions (SlideDual.code true true)).length+1
  tested := by decide +kernel
  entry := by rfl

theorem dual_bank_in (w : Window) {m d W} (B : Mat m d) (num : Bool) (p : ℕ) (hp : 257<p)
    (rank : FullColRank B) (lim : LLL.limit p m d ≤ w.hi) (rows : m ≤ w.hi)
    (widths : KernDual.DualWidths B W (w.env 0).width) :
    Top.PRule w (code (SlideDual.code true num)) (SizePass.owned p m d \ holes)
      [reg 160 m,reg 161 d,reg 164 p,SlideMemory.basis p B]
      [reg 173 (SizePass.baseR p m d),SlideMemory.basis (SizePass.baseR p m d) (SlideDual.resultMatrix B true num)]
      (SlideDual.arrayFee B) := by
  have run := KernDual.dualP w B true num p hp rank lim rows widths
  have protect (proof : BankProof (SlideDual.code true num)) := protectP proof.tree proof.size proof.tested
    (fun u (h : Known [reg 160 m,reg 161 d,reg 164 p,SlideMemory.basis p B] u) =>
      proof.entry ▸ matrix_holds hp ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1)) run
  cases num
  · exact protect reverseProof
  · exact protect returnProof

theorem block_bank {m d} (B : Mat m d) (start len p : ℕ) (hp : 257<p) (rank : FullColRank B) :
    PaidRule (code SlideBlock.arrayCode) (SlideBlock.owned p m d len \ holes)
      [reg 160 m,reg 161 d,reg 164 p,reg 182 start,reg 183 len,SlideMemory.basis p B]
      [reg 184 (SlideBlock.target p m d),SlideMemory.basis (SlideBlock.target p m d) (C5.block B start len)]
      (Kern.blockSteps m d len (SlideGramSize.gramWidth B)) := by
  let W := SlideGramSize.gramWidth B
  refine ⟨⟨0,SlideBlock.limit p m d len+start+3*len+1,3*W+2+(1+m*(2*W+1))⟩,?_⟩
  intro w fit
  have ht := fit.1
  have hx := fit.2
  change SlideBlock.limit p m d len+start+3*len+1 ≤ w.hi at ht
  change 3*W+2+(1+m*(2*W+1)) ≤ (w.env 0).width at hx
  have one : 1≤W := by dsimp [W,SlideGramSize.gramWidth]; have h := Nat.one_le_pow 2 (C5.width B+2) (by omega); omega
  exact block_bank_in (W := W) w B start len p hp ⟨one,by omega,by omega,by omega,by omega⟩
    (SlideGramSize.gramOperands B rank) (by omega) (by omega) (by omega)

theorem dual_bank {m d} (B : Mat m d) (num : Bool) (p : ℕ) (hp : 257<p) (rank : FullColRank B) :
    PaidRule (code (SlideDual.code true num)) (SizePass.owned p m d \ holes)
      [reg 160 m,reg 161 d,reg 164 p,SlideMemory.basis p B]
      [reg 173 (SizePass.baseR p m d),SlideMemory.basis (SizePass.baseR p m d) (SlideDual.resultMatrix B true num)]
      (SlideDual.arrayFee B) := by
  have input (u : Memory) (h : Known [reg 160 m,reg 161 d,reg 164 p,SlideMemory.basis p B] u) :=
    matrix_holds hp ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1)
  cases num
  · exact reverseProof.sharpen (dualRegsPaid B true false p hp rank) input
  · exact returnProof.sharpen (dualRegsPaid B true true p hp rank) input

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
