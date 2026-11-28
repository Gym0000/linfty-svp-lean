import LinftySVP.Layered.Impl.Terminal.RadixPricedScatter
import LinftySVP.Layered.Impl.Terminal.RadixPricedHeads

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal
open private Machine.sortPass from LinftySVP.Layered.Impl.Terminal.Index
open private Sort.bank_after from LinftySVP.Layered.Impl.Terminal.RadixRound

theorem pass {w : Window} (xs : List Radix.Record) {src dst p D : ℕ} {m : Memory} (bank : Bank src dst xs.length p D m)
    (ls : 257<src) (ld : 257<dst) (sep : Separate src dst xs.length) (stored : Pairs m src xs)
    (srcRoom : src+2*xs.length ≤ w.hi) (dstRoom : dst+2*xs.length ≤ w.hi)
    (words : ∀ x ∈ xs, bits x.key ≤ (w.env 0).width ∧ bits x.id ≤ (w.env 0).width)
    (dw : bits (D : ℤ) ≤ (w.env 0).width) (twice : bits (((D*2 : ℕ):ℤ)) ≤ (w.env 0).width)
    (stop : bits (((p+1 : ℕ):ℤ)) ≤ (w.env 0).width) :
    ∃ u k, Steps w Machine.sortPass m u k ∧ k ≤ 29*xs.length+19 ∧ SameOutside (roundWrites dst xs.length) m u ∧
      Bank dst src xs.length p (D*2) u ∧ u 153=(p+1 : ℕ)-(↑(D*2 : ℕ) : ℤ) ∧ Pairs u dst (Radix.pass D xs) := by
  let a := evalBlock countHead m
  have top : 256 < w.hi := by omega
  have first := count_header (w := w) bank top (by omega) (by omega)
  have f := block_frame (D := {152,153,154}) countHead m (by decide)
  have ba := Sort.bank_after bank f (by decide)
  have start : a 152=(src : ℤ) ∧ a 153=(xs.length : ℤ) ∧ a 154=0 := by
    simp [a,countHead,Machine.mov,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,bank.source,bank.total,bank.zero]
  have fresh := stored.keep (fun i hi _ => f _ (by simp; omega))
  obtain ⟨b,k₁,count,b₁,g,out⟩ := Priced.count (w := w) xs D a src 0 ls fresh start.1 start.2.2 ba.divisor ba.one ba.two start.2.1
    srcRoom (by omega) (fun x h => (words x h).1) dw
  have bb := Sort.bank_after ba g (by decide)
  let zeros := (Radix.bucket (D : ℤ) false xs).length
  let split := dst+2*zeros
  have z : b 154=(zeros : ℤ) := by simpa [zeros] using out
  let c := evalBlock scatterHead b
  have bins := Radix.buckets_length (D : ℤ) xs
  have head := scatter_header (w := w) bb z top (by omega) dstRoom (by (dsimp [zeros]; omega))
  have h := block_frame (D := {152,153,157,158}) scatterHead b (by decide)
  have bc := Sort.bank_after bb h (by decide)
  have ptrs : c 152=(src : ℤ) ∧ c 153=(xs.length : ℤ) ∧ c 157=(dst : ℤ) ∧ c 158=(split : ℤ) := by
    simp [c,scatterHead,Machine.mov,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,
      bb.source,bb.target,bb.total,bb.zero,bb.two,z,split,mul_comm]
  have pre := (f.union_trans g).union_trans h
  have limit : split+2*(Radix.bucket (D : ℤ) true xs).length=dst+2*xs.length := by
    have := Radix.buckets_length (D : ℤ) xs; dsimp [split,zeros]; omega
  have fresh' : Pairs c src xs := stored.keep (fun i hi _ => pre _ (by simp [countWrites,countRegs,show ctl=256 by rfl]; omega))
  obtain ⟨v,k₂,scatter,b₂,fr,zeroBlock,oneBlock⟩ := Priced.scatter (w := w) xs D c src dst split ls ld le_rfl
    (by change src+2*xs.length ≤ dst ∨ split+2*(Radix.bucket (D : ℤ) true xs).length ≤ src; rwa [limit])
    fresh' ptrs.1 ptrs.2.2.1 ptrs.2.2.2 bc.divisor bc.one bc.two ptrs.2.1 srcRoom
    (by change split+2*(Radix.bucket (D : ℤ) true xs).length ≤ w.hi; rwa [limit]) words dw
  have heapEnd : bucketEnd split (D : ℤ) true xs=dst+2*xs.length := limit
  have splitLo : dst ≤ split := Nat.le_add_right ..
  have frame (i : ℕ) (small : i ≤ 256) (clean : i ∉ scatterBank) := fr i (by
    simp only [scatterWrites,Finset.mem_union,Finset.mem_Ico,not_or]; exact ⟨clean,by omega,by omega⟩)
  have bv : Bank src dst xs.length p D v := ⟨(frame _ (by decide) (by decide)).trans bc.source,
    (frame _ (by decide) (by decide)).trans bc.target,(frame _ (by decide) (by decide)).trans bc.total,
    (frame _ (by decide) (by decide)).trans bc.divisor,(frame _ (by decide) (by decide)).trans bc.stop,
    (frame _ (by decide) (by decide)).trans bc.zero,(frame _ (by decide) (by decide)).trans bc.one,
    (frame _ (by decide) (by decide)).trans bc.two⟩
  let u := evalBlock swapOps v
  have last := swap_header (w := w) bv top (by omega) (by omega) dw twice stop
  have full := first.seq (count.seq (head.seq (scatter.seq (last.seq (Steps.skip w u)))))
  obtain ⟨u',j,prior,_,out⟩ := Sort.sort_pass xs bank ls ld sep stored
  obtain ⟨_,priced⟩ := prior.realize
  have real : Steps w Machine.sortPass m u (3+(k₁+(5+(k₂+(5+0))))) := full
  obtain rfl := ReduceBasis.ArrayKernel.uniqueMemory real priced
  exact ⟨u,_,real,by omega,out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
