import LinftySVP.Layered.Impl.ReduceBasis.MVFilterRecord
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerProbeDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26
open private fullPrefix from LinftySVP.Layered.Impl.ReduceBasis.MVScoreCostV2

theorem priced_coefficient_count {d} (z : Coeff d) (ptr out : R) (v : Memory) (p : ℕ)
    (ph : 67≤ptr.val) (oh : 67≤out.val) (diff : ptr.val≠out.val) (notRank : out.val≠rank.val)
    (data : CoeffAt v p z) (arg : v ptr.val=(p : ℤ)) (dim : v rank.val=(d : ℤ)) (lit : Literals v) :
    Executed.count (seqs (pricedCoefficient ptr out)) v ≤ 12+SlideMemory.vectorFee d (zwidth z) := by
  obtain ⟨b,wide,_,_⟩ := coeffWidth_path ptr out p z v ph oh diff notRank lit dim arg data
  have wc := coeffWidth_count ptr out p z v ph oh diff notRank lit dim arg data
  let tail := seqs [op (.add widthArg wb out),charge]
  obtain ⟨_,run,le⟩ := straight_count (t := tail) (n := 12) rfl b
  change Executed.count (.seq (coeffWidth ptr out) tail) v≤_
  rw [Executed.seq wide run]; omega

theorem origin_score_width {m d} (B : Mat m d) (z : Coeff d) (W : ℕ) (wb : width B≤W) (wz : zwidth z≤W) :
    Rational.Width (C5.score B 0 z) (scoreWidth m d W) := by
  have value := fullPrefix B (0 : Point m) z m le_rfl wb wz (fun j => by
    change Rational.Width 0 W
    exact width_mono (show Rational.Width 0 1 from ⟨by decide,by decide⟩) (by unfold C5.width at wb; omega))
  simpa [qsum_full,C5.score,normSq] using value

namespace Filter

private theorem bump_count {m : Memory} (q : ℚ) (val : Rational.Pair m 108 q) (lit : Literals m) :
    Executed.count (seqs bumpParts) m ≤ 24+5*numBits q := by
  obtain ⟨a,num,ma,_⟩ := bitLength_path metric 140 m lit
  have la := local_literals (ma.mono (by decide : insert 140 integerScratch⊆locals 142)) lit
  obtain ⟨b,den,_,_⟩ := bitLength_path (metric+1) 141 a la
  have nc := Executed.paid (SlideMeasure.bitMeter metric 140 q.num) (show Literals m ∧ m metric.val=q.num from ⟨lit,val.num⟩)
  have dc := Executed.paid (SlideMeasure.bitMeter (metric+1) 141 (q.den : ℤ)) (show Literals a ∧ a (metric+1).val=(q.den : ℤ) from ⟨la,(ma 109 (by decide)).trans val.den⟩)
  let tail := seqs [op (.add 140 140 141),ifLT bitsMax 140 (op (mov bitsMax 140)) .skip,op (inc 227)]
  obtain ⟨_,last,lc⟩ := straight_count (t := tail) (n := 6) rfl b
  change Executed.count (.seq (bitLength metric 140) (.seq (bitLength (metric+1) 141) tail)) m≤_
  rw [Executed.seq num (den.seq last),Executed.seq den last]
  change Executed.count (bitLength metric 140) m≤9+5*q.num.natAbs.size at nc
  change Executed.count (bitLength (metric+1) 141) a≤9+5*q.den.size at dc
  unfold numBits; omega

theorem record_count {base i zp : ℕ} (m : Memory) (q : ℚ) (h : 257<base) (idx : m 227=(i : ℤ))
    (ptr : m Sort.src.val=(base : ℤ)) (z : m vec.val=(zp : ℤ)) (val : Rational.Pair m 108 q) (bits : ℕ)
    (previous : m bitsMax.val=(bits : ℤ)) (lit : Literals m) :
    Executed.count (seqs recordParts) m ≤ 32+5*numBits q := by
  let put := Sort.atRecord base i
  have high : 257<put := by dsimp [put,Sort.atRecord]; omega
  obtain ⟨b,pos,mb,slot⟩ := Sort.address_path 221 Sort.src 227 m base i ptr idx (by decide) (by decide)
  obtain ⟨e,store,be,entry⟩ := store_path b q high slot ((mb _ (by decide)).trans z) (keepPair mb (by decide) (by decide) val)
    (local_literals (mb.mono (by decide : ({48,(221 : R).val} : Finset ℕ)⊆locals 222)) lit)
  let W := ({48,221} : Finset ℕ)∪words put 3
  have me : SameOutside W m e := (mb.mono ((show ({48,(221 : R).val} : Finset ℕ)⊆{48,221} by decide).trans Finset.subset_union_left)).trans
    (be.mono (Finset.union_subset_union (by decide) (by rfl)))
  have keep (r : R) (free : r.val∉({48,221} : Finset ℕ)) := me r.val (Finset.notMem_union.mpr ⟨free,fun hit => by have lo := (Finset.mem_Ico.mp hit).1; have := r.isLt; omega⟩)
  have qE : Rational.Pair e 108 q := ⟨(keep 108 (by decide)).trans val.num,(keep 109 (by decide)).trans val.den⟩
  have le : Literals e := ⟨(keep 44 (by decide)).trans lit.1,(keep 45 (by decide)).trans lit.2.1,(keep 46 (by decide)).trans lit.2.2⟩
  obtain ⟨_,bump,_,_,_⟩ := bump_path q i bits qE ((keep 227 (by decide)).trans idx) ((keep bitsMax (by decide)).trans previous) le
  have bc := bump_count q qE le
  have pc := Executed.straight_bound pos (k := 3) rfl
  have sc := Executed.straight_bound store (k := 5) rfl
  let fin := store.seq (Physical.skip _)
  rw [show recordParts=[Sort.record 221 Sort.src 227,block storeKey]++bumpParts from rfl,
    Executed.append_count (xs := [Sort.record 221 Sort.src 227,block storeKey]) (ys := bumpParts) (pos.seq fin) bump]
  change Executed.count (.seq (Sort.record 221 Sort.src 227) (.seq (block storeKey) .skip)) m+_≤_
  rw [Executed.seq pos fin,Executed.seq store (Physical.skip _),Executed.skip]; omega

end Filter
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
