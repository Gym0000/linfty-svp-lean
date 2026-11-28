import LinftySVP.Layered.Impl.ReduceBasis.MVRankNext

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 14000

theorem loop_path (filter : Filter.BodyCorrect) {m d B p} (r : ℕ) (dim : r≤d) (v : Memory)
    (h : @Frame m d B p r dim v) (ops pk : ℕ) (cash : Ledger v (ops+(prefixResult B r dim).localOps) (max pk (prefixResult B r dim).peak)) :
    ∃ u, Physical (.whilePos remaining next) v u ∧ SameOutside (stepArea p m d) v u ∧ Frame B p d le_rfl u ∧
      Ledger u (ops+(C5.rankFacets d B).localOps) (max pk (C5.rankFacets d B).peak) := by
  let D := stepArea p m d
  have ctlD : ctl∈D := Finset.mem_union_left _ (by decide)
  by_cases more : r<d
  · have on : 0 < v remaining.val := by rw [h.left]; exact_mod_cast Nat.sub_pos_of_lt more
    obtain ⟨b,first,vb,nextF,pay⟩ := next_path filter h more ops pk cash
    have reset : SameOutside {ctl} b (b.update ctl 1) := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    obtain ⟨u,tail,bu,endF,bill⟩ := loop_path filter (r+1) more _ nextF.reset ops pk (pay.keep reset (by decide) (by decide))
    exact ⟨_,Physical.more on first tail,(vb.update ctlD 1).trans bu,endF,bill⟩
  · obtain rfl : r=d := by omega
    have off : ¬0 < v remaining.val := by simp [h.left]
    have reset : SameOutside {ctl} v (v.update ctl 1) := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    exact ⟨_,Physical.stop off,(SameOutside.refl _ _).update ctlD 1,h.reset,cash.keep reset (by decide) (by decide)⟩
termination_by d-r
decreasing_by omega

def startParts : List Text := [block [mov fullRank rank,mov saved arena],powerTwo fullRank 248,
  block [.mul aux 248 rank,.add aux aux aux,.add work saved aux,mov remaining rank,.const rank 0,mov facets saved,.const count 0,inc ledger]]
def startRegs : Finset ℕ := {49,52,161,166,167,216,240,241,242,243,248,ctl}

theorem initial_path {m d p : ℕ} (B : Mat m d) (v : Memory) (matrix : BasisAt B p (2*d) v) (lit : Literals v)
    (area : v arena.val=(savedAt p m d : ℤ)) (ops pk : ℕ) (meter : Ledger v ops pk) :
    ∃ a, Physical (seqs startParts) v a ∧ SameOutside startRegs v a ∧ Frame B p 0 (Nat.zero_le _) a ∧
      Ledger a (ops+(prefixResult B 0 (Nat.zero_le _)).localOps) (max pk (prefixResult B 0 (Nat.zero_le _)).peak) := by
  let sv := savedAt p m d
  let w := workAt p m d
  let init : Ops := [mov fullRank rank,mov saved arena]
  let e := evalBlock init v
  obtain ⟨enter, ve⟩ := Physical.blockFrame init v {240,241}
  have old : v 161=(d : ℤ) := matrix.columns
  have pointer : v 168=(sv : ℤ) := area
  have zz : v 44=0 := lit.1
  have desc : e fullRank.val=(d : ℤ) ∧ e saved.val=(sv : ℤ) := by
    simp [e,init,fullRank,saved,rank,arena,zero,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,old,pointer,zz]
  obtain ⟨b,pow,eb,num⟩ := powerTwo_path fullRank 248 d e desc.1
    (local_literals (ve.mono (by decide : ({240,241} : Finset ℕ)⊆locals 242)) lit) (by decide) (by decide)
  let os : Ops := [.mul aux 248 rank,.add aux aux aux,.add work saved aux,mov remaining rank,.const rank 0,
    mov facets saved,.const count 0,inc ledger]
  let a := evalBlock os b
  let W : Finset ℕ := {49,161,166,167,216,242,243}
  obtain ⟨initR, ba⟩ := Physical.blockFrame os b W
  have vb : SameOutside startRegs v b := (ve.mono (by decide)).trans (eb.mono (by decide))
  have va := vb.trans (ba.mono (by decide : W⊆startRegs))
  have bdim : b 161=(d : ℤ) := (eb 161 (by decide)).trans ((ve 161 (by decide)).trans old)
  have bsv : b 241=(sv : ℤ) := (eb _ (by decide)).trans desc.2
  have powB : b 248=((2^d : ℕ) : ℤ) := num
  have bz : b 44=0 := (vb _ (by decide)).trans zz
  have oneB : b 45=1 := (vb _ (by decide)).trans lit.2.1
  have opsB : b 216=(ops : ℤ) := (eb 216 (by decide)).trans ((ve 216 (by decide)).trans meter.1)
  have raw : MatrixData B p a := ⟨matrix.above,fun i j => keepPair va (by have h := matrix.above; simp [startRegs,show ctl=256 from rfl]; omega)
    (by have h := matrix.above; simp [startRegs,show ctl=256 from rfl]; omega) (matrix.cell i j)⟩
  have vals : a 161=0 ∧ a 242=(w : ℤ) ∧ a 243=(d : ℤ) ∧ a 166=(sv : ℤ) ∧ a 167=0 ∧ a 216=((ops+1 : ℕ) : ℤ) := by
    simp [a,os,rank,work,remaining,saved,facets,count,ledger,aux,zero,one,inc,mov,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,bdim,bsv,powB,bz,oneB,opsB,w,workAt,sv,savedAt]; ring
  refine ⟨_,enter.seq (pow.seq (initR.seq (Physical.skip _))),va,
    ⟨raw,(va _ (by decide)).trans matrix.height,vals.1,(va _ (by decide)).trans matrix.pitch,(va _ (by decide)).trans matrix.first,
      (ba _ (by decide)).trans bsv,vals.2.1,by change a 243=((d-0 : ℕ) : ℤ); simpa only [Nat.sub_zero] using vals.2.2.1,vals.2.2.2.1,vals.2.2.2.2.1,
      fun j => Fin.elim0 j,local_literals (va.mono (by decide : startRegs⊆locals 256)) lit⟩,vals.2.2.2.2.2,?_⟩
  simpa [peak,prefixResult,C5.rankFacets,paid] using (va _ (by decide : 217∉startRegs)).trans meter.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
