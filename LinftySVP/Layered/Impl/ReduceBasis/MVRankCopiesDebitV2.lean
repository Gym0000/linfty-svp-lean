import LinftySVP.Layered.Impl.ReduceBasis.MVVectorCopyCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVRankLoop
import LinftySVP.Layered.Impl.ReduceBasis.MVSortMeterPaidV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 10000

theorem powerTwo_count (arg dst : R) (n : ℕ) (m : Memory) (entry : m arg.val=(n : ℤ))
    (lit : Literals m) (dh : 52<dst.val) (ad : arg.val≠dst.val) :
    Executed.count (powerTwo arg dst) m=5+5*n := by
  let os : Ops := [.const dst 1,mov 52 arg]
  let step : Ops := [.add dst dst dst,dec 52]
  let loop := Named.Stmt.whilePos (52 : R) (block step)
  have go (k : ℕ) (a : Memory) (len : a 52=(k : ℤ)) (oneA : a 45=1) :
      ∃ b, Physical loop a b ∧ Executed.count loop a=3+5*k := by
    induction k generalizing a with
    | zero =>
      have off : ¬0<a 52 := by simp [len]
      exact ⟨_,Physical.stop off,Executed.stop off⟩
    | succ k ih =>
      have path := Physical.blockRun step a (by simp [step,dec,Named.Op.lower])
      let b := (evalBlock step a).update ctl 1
      have len' : b 52=(k : ℤ) := by
        simp [b,step,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
          show (52 : ℕ)≠dst.val by omega,show (45 : ℕ)≠dst.val by omega,len,oneA]
      have oneB : b 45=1 := by
        simp [b,step,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
          show (45 : ℕ)≠dst.val by omega,oneA]
      obtain ⟨v,run,bd⟩ := ih b len' oneB
      have on : 0<a 52 := by rw [len]; positivity
      refine ⟨_,Physical.more on path run,?_⟩
      change Executed.count (.whilePos (52 : R) (block step)) a=_ 
      rw [Executed.whileMore on path run,Executed.block step a (by simp [step,dec,Named.Op.lower])]
      change 3+2+Executed.count loop b=_
      omega
  let a := evalBlock os m
  have start := Physical.blockRun os m (by simp [os,mov,Named.Op.lower])
  have val : a 52=(n : ℤ) := by simp [a,os,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    ad,show (44 : ℕ)≠dst.val by omega,entry,lit.1]
  have oneA : a 45=1 := by simp [a,os,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    show (45 : ℕ)≠dst.val by omega,lit.2.1]
  obtain ⟨u,run,cost⟩ := go n a val oneA
  change Executed.count (.seq (block os) (.seq loop .skip)) m=_
  rw [Executed.seq start (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,
    Executed.block os m (by simp [os,mov,Named.Op.lower])]
  change 2+(Executed.count loop a+0)=_; omega

namespace Rank

theorem initial_count {m d p} (B : Mat m d) (v : Memory) (mat : BasisAt B p (2*d) v) (lit : Literals v) :
    Executed.count (seqs startParts) v=15+5*d := by
  let init : Ops := [mov fullRank rank,mov saved arena]
  let a := evalBlock init v
  have enter := Physical.blockRun init v (by simp [init,mov,Named.Op.lower])
  have fr := evalBlock_frame (d := ({240,241} : Finset ℕ)) (ops := init) (m := v) (by
    simp [init,mov,fullRank,saved,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have old : v 161=(d : ℤ) := mat.columns
  have val : a fullRank.val=(d : ℤ) := by simp [a,init,fullRank,rank,saved,mov,arena,zero,evalBlock,Op.eval,
    Named.Op.lower,bank,Finsupp.update_apply,lit.1,old]
  have la := local_literals (fr.mono (by decide : ({240,241} : Finset ℕ)⊆locals 242)) lit
  obtain ⟨b,pow,_,_⟩ := powerTwo_path fullRank 248 d a val la (by decide) (by decide)
  have time := powerTwo_count fullRank 248 d a val la (by decide) (by decide)
  let os : Ops := [.mul aux 248 rank,.add aux aux aux,.add work saved aux,mov remaining rank,
    .const rank 0,mov facets saved,.const count 0,inc ledger]
  have endRun := Physical.blockRun os b (by simp [os,mov,inc,Named.Op.lower])
  let tail := endRun.seq (Physical.skip _)
  change Executed.count (.seq (block init) (.seq (powerTwo fullRank 248) (.seq (block os) .skip))) v=_
  rw [Executed.seq enter (pow.seq tail),Executed.seq pow tail,Executed.seq endRun (Physical.skip _),Executed.skip,
    Executed.block init v (by simp [init,mov,Named.Op.lower]),Executed.block os b (by simp [os,mov,inc,Named.Op.lower])]
  change 2+(Executed.count (powerTwo fullRank 248) a+(8+0))=_; omega

theorem copy_count {d src dst : ℕ} (L : List (Coeff d)) (m : Memory) (sh : 257<src) (dh : 257<dst)
    (apart : dst+L.length*d ≤ src) (S : Packed m src L) (ptr : m Enum.output.val=(src : ℤ))
    (dest : m facets.val=(dst : ℤ)) (dim : m rank.val=(d : ℤ)) (total : m count.val=(L.length : ℤ)) (lit : Literals m) :
    Executed.count copyBody m ≤ 5+(13+11*d)*L.length := by
  let D := copyRegs∪words dst (L.length*d)
  let stRegs := vecTemps∪({49,246,247} : Finset ℕ)
  let W := stRegs∪words dst (L.length*d)
  let I (_ : ℕ) (a : Memory) := SameOutside D m a
  have ctr : cursors 244 245⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have lower : copyRegs⊆Finset.Ico 10 257 := by decide
  have old {a : Memory} (fr : SameOutside D m a) (r : R) (no : r.val∉copyRegs) := fr r.val (by
    have := r.isLt; simp [D,words,no]; omega)
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 244 245) a b) (h : I j a) : I j b := h.trans (f.mono ctr)
  have free (r : R) (no : r.val∉stRegs) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  change Executed.count (times 244 245 count copyStep) m ≤ _
  rw [show 13+11*d=5+(8+11*d) by omega]
  apply Executed.times_const (P := I) (D := W) (8+11*d) (by decide) (by decide) (by decide) (by decide)
    (free 244 (by decide)) (free 245 (by decide)) (free 45 (by decide)) stable _ m (SameOutside.refl _ _) total lit.1 lit.2.1
  intro j a h ix _ _
  change a 244=(j.val : ℤ) at ix
  let os : Ops := [.mul aux 244 rank,.add 246 Enum.output aux,.add 247 facets aux]
  let b := evalBlock os a
  have enter := Physical.blockRun os a (by simp [os,Named.Op.lower])
  let T : Finset ℕ := {49,246,247}
  have ab := evalBlock_frame (ops := os) (m := a) (d := T) (by simp [os,T,aux,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have pref := h.trans (ab.mono ((show T⊆copyRegs by decide).trans Finset.subset_union_left))
  have s : a 198=(src : ℤ) := (old h Enum.output (by decide)).trans ptr
  have t : a 166=(dst : ℤ) := (old h facets (by decide)).trans dest
  have r : a 161=(d : ℤ) := (old h rank (by decide)).trans dim
  have loc : b 246=((src+j.val*d : ℕ) : ℤ) ∧ b 247=((dst+j.val*d : ℕ) : ℤ) := by
    simp [b,os,aux,rank,facets,Enum.output,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,s,t,r]
  have remain := S.keep pref (by
    intro k hit; have lo := (Finset.mem_Ico.mp hit).1
    exact Finset.notMem_union.mpr ⟨fun x => by have u := (Finset.mem_Ico.mp (lower x)).2; omega,
      fun x => by have u := (Finset.mem_Ico.mp x).2; omega⟩)
  have boundary := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at boundary
  have lb : Literals b := ⟨(old pref 44 (by decide)).trans lit.1,(old pref 45 (by decide)).trans lit.2.1,(old pref 46 (by decide)).trans lit.2.2⟩
  have db := (old pref rank (by decide)).trans dim
  obtain ⟨u,copy,bu,_⟩ := copyZ_path 247 246 (dst+j.val*d) (src+j.val*d) L[j] b (by omega) (by decide) (by decide)
    loc.2 loc.1 db lb (remain j) (ReadableDuring.right (by omega))
  have cap := copyZ_count 247 246 (dst+j.val*d) (src+j.val*d) b (by omega) (Or.inr (by omega)) (by decide) (by decide)
    loc.2 loc.1 db lb
  have stepFrame : SameOutside W a u := (ab.mono ((show T⊆stRegs by decide).trans Finset.subset_union_left)).trans
    (bu.mono (Finset.union_subset_union (by decide : vecTemps⊆stRegs) (by intro k hit; simp [words] at hit ⊢; omega)))
  refine ⟨_,enter.seq (copy.seq (Physical.skip _)),stepFrame,h.trans (stepFrame.mono
    (Finset.union_subset_union (by decide : stRegs⊆copyRegs) (by rfl))),?_⟩
  change Executed.count (.seq (block os) (.seq (copyZ 247 246) .skip)) a ≤ _
  rw [Executed.seq enter (copy.seq (Physical.skip _)),Executed.seq copy (Physical.skip _),Executed.skip,
    Executed.block os a (by simp [os,Named.Op.lower])]
  change 3+(Executed.count (copyZ 247 246) b+0) ≤ _; omega

end Rank
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
