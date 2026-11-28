import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBilling
import LinftySVP.Layered.Impl.ReduceBasis.MVScoredFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel

def storeKey : Ops := qwrite 221 metric++[.add addr 221 two,.store addr vec]
def recordParts : List Text := [Sort.record 221 Sort.src 227,block storeKey]++bumpParts
def recordRegs := bumpRegs∪{48,221}

theorem store_path {p zp : ℕ} (m : Memory) (q : ℚ) (high : 257<p) (ptr : m 221=(p : ℤ))
    (arg : m vec.val=(zp : ℤ)) (val : Rational.Pair m 108 q) (lit : Literals m) :
    ∃ u, Physical (block storeKey) m u ∧ SameOutside ({48}∪words p 3) m u ∧ Sort.Record u p (q,(zp : ℤ)) := by
  let b := evalBlock (qwrite 221 metric) m
  obtain ⟨mb,pair⟩ := Sort.save_score 221 metric m p q high (by decide) ptr (by decide) lit.2.1 val
  let os : Ops := [.add addr 221 two,.store addr vec]
  let u := evalBlock os b
  have rp : b 221=(p : ℤ) := (mb 221 (by simp; omega)).trans ptr
  have z : b 136=(zp : ℤ) := (mb 136 (by simp; omega)).trans arg
  have tw : b 46=2 := (mb 46 (by simp; omega)).trans lit.2.2
  have pos : ((p : ℤ)+2).toNat=p+2 := by omega
  have bu : SameOutside {48,p+2} b u := evalBlock_frame (by
    simp [os,addr,two,vec,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,rp,tw,pos])
  let D := ({48} : Finset ℕ)∪words p 3
  have fr : SameOutside D m u := (mb.mono (by intro j hit; simp [D,words] at hit ⊢; omega)).trans (bu.mono (by intro j hit; simp [D,words] at hit ⊢; omega))
  have run := Physical.blockRun storeKey m (by simp [storeKey,qwrite,Named.Op.lower])
  refine ⟨u,by simpa only [storeKey,eval_append] using run,fr,keepPair bu (by simp; omega) (by simp; omega) pair,?_⟩
  simp [u,os,vec,two,addr,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rp,tw,pos,z]

theorem record_path {base i zp : ℕ} (m : Memory) (q : ℚ) (h : 257<base) (idx : m 227=(i : ℤ))
    (ptr : m Sort.src.val=(base : ℤ)) (z : m vec.val=(zp : ℤ)) (val : Rational.Pair m 108 q) (bits : ℕ)
    (previous : m bitsMax.val=(bits : ℤ)) (lit : Literals m) :
    let put := Sort.atRecord base i
    ∃ u, Physical (seqs recordParts) m u ∧ SameOutside (recordRegs∪words put 3) m u ∧ Sort.Record u put (q,(zp : ℤ)) ∧
      u 227=((i+1 : ℕ) : ℤ) ∧ u 207=(max bits (numBits q) : ℕ) := by
  intro put
  have high : 257<put := by dsimp [put,Sort.atRecord]; omega
  obtain ⟨b,pos,mb,slot⟩ := Sort.address_path 221 Sort.src 227 m base i ptr idx (by decide) (by decide)
  obtain ⟨e,store,be,entry⟩ := store_path b q high slot ((mb _ (by decide)).trans z) (keepPair mb (by decide) (by decide) val)
    (local_literals (mb.mono (by decide : ({48,(221 : R).val} : Finset ℕ)⊆locals 222)) lit)
  let W := ({48,221} : Finset ℕ)∪words put 3
  have me : SameOutside W m e := (mb.mono ((show ({48,(221 : R).val} : Finset ℕ)⊆{48,221} by decide).trans Finset.subset_union_left)).trans
    (be.mono (Finset.union_subset_union (by decide) (by rfl)))
  have keep (r : R) (free : r.val∉({48,221} : Finset ℕ)) := me r.val (Finset.notMem_union.mpr ⟨free,fun hit => by have lo := (Finset.mem_Ico.mp hit).1; have := r.isLt; omega⟩)
  have qE : Rational.Pair e 108 q := ⟨(keep 108 (by decide)).trans val.num,(keep 109 (by decide)).trans val.den⟩
  obtain ⟨u,bump,eu,next,width⟩ := bump_path q i bits qE ((keep 227 (by decide)).trans idx) ((keep bitsMax (by decide)).trans previous)
    ⟨(keep 44 (by decide)).trans lit.1,(keep 45 (by decide)).trans lit.2.1,(keep 46 (by decide)).trans lit.2.2⟩
  exact ⟨_,Physical.append (xs := [Sort.record 221 Sort.src 227,block storeKey]) (ys := bumpParts) (pos.seq (store.seq (Physical.skip _))) bump,
    (me.mono (Finset.union_subset_union (by decide : ({48,221} : Finset ℕ)⊆recordRegs) (by rfl))).trans
      (eu.mono ((show bumpRegs⊆recordRegs by decide).trans Finset.subset_union_left)),entry.bank high eu (by decide),next,width⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
