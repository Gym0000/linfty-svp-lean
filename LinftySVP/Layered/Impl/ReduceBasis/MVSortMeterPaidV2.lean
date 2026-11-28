import LinftySVP.Layered.Impl.ReduceBasis.MVSortCreditV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV

private theorem meterCount (n : ℕ) (v : Memory) (ct : v Sort.n.val=(n : ℤ)) (lit : Literals v) :
    Executed.count Filter.sortCharge v ≤ 21+5*n.size := by
  obtain ⟨a,rd,_,_⟩ := bitLength_path Sort.n 140 v lit
  have bitsCost := Executed.paid (SlideMeasure.bitMeter Sort.n 140 (n : ℤ)) ⟨lit,ct⟩
  let os : Ops := [inc 140,.add 141 Sort.n one,.mul 140 140 141,.add 142 Filter.bitsMax rank,
    .add 142 142 two,.mul 142 142 142,.mul 142 142 142,.mul 142 142 142,.const 143 64,
    .mul 142 142 143,.mul 140 140 142,.add ledger ledger 140]
  have write := Physical.blockRun os a (by simp [os,inc,Named.Op.lower])
  change Executed.count (.seq (bitLength Sort.n 140) (.seq (block os) .skip)) v ≤ _
  rw [Executed.seq rd (write.seq (Physical.skip _)),Executed.seq write (Physical.skip _),Executed.skip,
    Executed.block os a (by simp [os,inc,Named.Op.lower])]
  change Executed.count (bitLength Sort.n 140) v+(12+0) ≤ _
  change Executed.count (bitLength Sort.n 140) v ≤ 9+5*n.size at bitsCost
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
