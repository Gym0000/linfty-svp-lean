import LinftySVP.Layered.Impl.ReduceBasis.MVPickDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVPreparedReturn
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicLLLStartDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLNumericalV2

import LinftySVP.Layered.Proofs.C5.WorkBitsTrace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26
open private C5.position_zero from LinftySVP.Layered.Proofs.C5.Voronoi

private theorem fee_meter {m d} (B : Mat m d) (z : Coeff d) :
    2*(5+SlideMemory.matrixFee m d (width B)) ≤ arithmeticFee (width B+zwidth z) := by
  let W := C5.width B+zwidth z+2
  have bill := SlideMemory.meter_polynomial (.matrix 0 0 0 0 B)
  change (3+(9+(1+(SlideMemory.matrixFee m d (width B)+(3+0)))))+10 ≤ 100*(width B+2)^3 at bill
  have bigger := Nat.pow_le_pow_left (show C5.width B+2≤W by dsimp only [W]; omega) 3
  have scale : 200 ≤ 64*W^5 := by
    have := Nat.pow_le_pow_left (show 2≤W by dsimp [W]; omega) 5; norm_num at this; omega
  have cap : 200*W^3 ≤ 64*W^8 := by
    calc _ ≤ (64*W^5)*W^3 := Nat.mul_le_mul_right _ scale
         _ = _ := by ring
  change _ ≤ 64*W^8
  omega

/-- Every nonempty final fold also pays for measuring its input matrix and
for both entry blocks of prepared. This uses the unspent part of one visit. -/
theorem body_and_meter {m d p s vp : ℕ} {v : Memory} (B : Mat m d) (V : List (Coeff d))
    (hd : 0<d) (nonempty : V≠[]) (mat : BasisAt B p s v) (wid : v wb.val=(width B : ℤ))
    (lit : Literals v) (fac : v facets.val=(vp : ℤ)) (ct : v count.val=(V.length : ℤ))
    (hi : 257<vp) (vecs : ∀ j : Fin V.length, CoeffAt v (vp+j.val*d) V[j])
    (ops pk : ℕ) (meter : Ledger v ops pk) :
    5+SlideMemory.matrixFee m d (width B)+Executed.count body v ≤ (C5.pick B V).work := by
  simpa [nonempty] using body_debit_with_reserve B V hd mat wid lit fac ct hi vecs ops pk meter
    (5+SlideMemory.matrixFee m d (width B)) (fee_meter B)

theorem prepared_count_rank {m d p} (B : Mat m d) {u : Memory} (hd : 0<d) (rk : FullColRank B)
    (src : BasisAt B p (2*d) u) (ar : u 168=(Rank.savedAt p m d : ℤ)) :
    ∃ b, BasisAt B p (2*d) b ∧ b 168=(Rank.savedAt p m d : ℤ) ∧ Literals b ∧ Ledger b 0 0 ∧
      Executed.count prepared u ≤ Executed.count Rank.body b + (C5.pick B (rankFacets d B).out).work := by
  obtain ⟨a,b,boot,start,ub,lb,meter⟩ := Face.init_path u
  have mb := src.keepBank ub (by decide) (by decide)
  have ab := (ub 168 (by decide)).trans ar
  let R := rankFacets d B
  let sv := Rank.savedAt p m d
  obtain ⟨c,rankRun,_,_,_,packed,billed,matC,litC,facetsC,lenC⟩ := Rank.body_path Filter.body_correct B mb lb ab 0 0 meter
  obtain ⟨e,measure,ce,width⟩ := basisWidth_path B p (2*d) c matC litC
  have countM := dense_width_count B matC litC
  have high : 257<sv := by have := src.above; dsimp [sv,Rank.savedAt]; omega
  have raw := packed.keep ce (by
    intro j hit; have lo := (Finset.mem_Ico.mp hit).1; change sv≤j at lo
    exact fun x => by have := (Finset.mem_Ico.mp ((show widthWrites⊆Face.bankArea by decide) x)).2; omega)
  have paid : Ledger e R.localOps R.peak := by simpa [R] using billed.keep ce (by decide) (by decide)
  have ma := matC.keepBank ce (by decide) (by decide)
  have le := local_literals (ce.mono (by decide : widthWrites⊆locals 153)) litC
  have fac := (ce _ (by decide : facets.val∉widthWrites)).trans facetsC
  have num := (ce _ (by decide : count.val∉widthWrites)).trans lenC
  have ne : R.out≠[] := by
    intro zero
    have nz := (C5.pick_shortest rk hd (rankFacets_correct B rk)).2.1
    change position B (C5.pick B R.out).out ≠ 0 at nz
    rw [zero] at nz
    change position B 0 ≠ 0 at nz
    exact nz (C5.position_zero B)
  obtain ⟨v,select,_,_,_⟩ := body_path B R.out ma width le fac num high raw _ _ paid
  have used := body_and_meter B R.out hd ne ma width le fac num high raw _ _ paid
  have fin := select.seq (Physical.skip _)
  have tail := (rankRun.seq (measure.seq fin)).seq (Physical.skip _)
  refine ⟨b,mb,ab,lb,meter,?_⟩
  change Executed.count (.seq constants (.seq initLedger (.seq (.seq Rank.body (.seq basisWidth (.seq body .skip))) .skip))) u ≤ _
  rw [Executed.seq boot (start.seq tail),Executed.seq start tail,Executed.seq (rankRun.seq (measure.seq fin)) (Physical.skip _),
    Executed.seq rankRun (measure.seq fin),Executed.seq measure fin,Executed.seq select (Physical.skip _),Executed.skip]
  have ib := Executed.straight_bound boot (k := 3) (by rfl)
  have is := Executed.straight_bound start (k := 2) (by rfl)
  change _ ≤ Executed.count Rank.body b+(C5.pick B R.out).work
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV FasterSVP.GDD26

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
