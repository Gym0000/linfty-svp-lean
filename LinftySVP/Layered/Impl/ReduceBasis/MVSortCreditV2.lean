import LinftySVP.Layered.Impl.ReduceBasis.MVSortPassCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicScanV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel

private theorem doubling_count {p q n' w} (budget : ℕ) (capacity : n' ≤ w * 2^budget)
    (lay : Layout p q n') (pos : 0<w) (rs : List (List Key)) (v : Memory)
    (proper : Proper w rs) (size : rs.flatten.length=n') (srcBuf : Buffer v p rs.flatten) (h : PassAt v p q n' w) :
    Executed.count (.whilePos passing pass) v ≤ 3+(13+63*n')*budget := by
  by_cases active : w<n'
  · cases budget with
    | zero => simp at capacity; omega
    | succ k =>
      obtain ⟨b,step,_,out,shape⟩ := pass_path lay rs h proper size srcBuf
      let e := b.update ctl 1
      have reset : SameOutside {ctl} b e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
      have head : PassAt e q p n' (w+w) := ⟨(reset _ (by decide)).trans shape.src,(reset _ (by decide)).trans shape.dst,
        (reset _ (by decide)).trans shape.n,(reset _ (by decide)).trans shape.span,(reset _ (by decide)).trans shape.passing,
        local_literals (reset.mono (by decide : ({ctl} : Finset ℕ)⊆locals 207)) shape.lit⟩
      have data := out.keep reset (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.destHigh; change i∉({256} : Finset ℕ); simp; omega)
      have cap : n' ≤ (w+w)*2^k := by
        calc n' ≤ w*2^(k+1) := capacity
             _ = (w+w)*2^k := by rw [pow_succ]; ring
      have pr := Proper.paired rs proper
      have len := (mergeRuns_length rs).trans size
      obtain ⟨_,tail,_⟩ := passes_path lay.flip (w+w) (by omega) (mergeRuns rs) e pr len data head
      have upper := doubling_count k cap lay.flip (by omega) (mergeRuns rs) e pr len data head
      have cost := pass_count lay rs h proper size srcBuf
      rw [Executed.whileMore (by (rw [h.passing]; omega)) step tail,Nat.mul_succ]
      change 3+Executed.count pass v+Executed.count (.whilePos passing pass) e ≤ _
      omega
  · rw [Executed.stop (by rw [h.passing]; omega)]
    omega

/-- Includes the initial header, every taken or failed guard, both clamped
ends of each pair, and the final buffer-role exchanges. -/
theorem code_count {p q : ℕ} (xs : List Key) (lay : Layout p q xs.length) (v : Memory)
    (srcPtr : v src.val=(p : ℤ)) (dstPtr : v dst.val=(q : ℤ)) (len : v n.val=(xs.length : ℤ))
    (lit : Literals v) (input : Buffer v p xs) :
    Executed.count code v ≤ 5+(13+63*xs.length)*xs.length.size := by
  let os : Ops := [.const span 1,.sub passing n span]
  let b := evalBlock os v
  have init := Physical.blockRun os v (by simp [os,Named.Op.lower])
  have vb := evalBlock_frame (ops := os) (m := v) (d := ({211,225} : Finset ℕ)) (by
    simp [os,span,passing,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have nV : v 206=(xs.length : ℤ) := len
  have start : b span.val=1 ∧ b passing.val=(xs.length : ℤ)-1 := by
    simp [b,os,span,passing,n,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nV]
  have prep : PassAt b p q xs.length 1 := ⟨(vb _ (by decide)).trans srcPtr,(vb _ (by decide)).trans dstPtr,
    (vb _ (by decide)).trans len,start.1,start.2,local_literals (vb.mono (by decide : ({211,225} : Finset ℕ)⊆locals 226)) lit⟩
  have data := input.keep vb (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.sourceHigh; simp; omega)
  have proper := singles_proper xs
  have size : (singles xs).flatten.length = xs.length := by simp
  have buf : Buffer b p (singles xs).flatten := by simpa using data
  obtain ⟨_,run,_⟩ := passes_path lay 1 (by decide) (singles xs) b proper size buf prep
  have cap : xs.length ≤ 1*2^xs.length.size := by simpa using (Nat.lt_size_self xs.length).le
  have upper := doubling_count xs.length.size cap lay (by decide) (singles xs) b proper size buf prep
  change Executed.count (.seq (block os) (.seq (.whilePos passing pass) .skip)) v ≤ _
  rw [Executed.seq init (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,
    Executed.block os v (by simp [os,Named.Op.lower])]
  change 2+(_+0) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
