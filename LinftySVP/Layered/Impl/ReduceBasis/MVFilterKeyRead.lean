import LinftySVP.Layered.Impl.ReduceBasis.MVFilterSave

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 9000

def readKey := qread key 221++[.add addr 221 two,.load vec addr]
def readParts : List Text := [Sort.record 221 Sort.src 228,block readKey]
def readRegs : Finset ℕ := {48,136,144,145,221}
theorem key_read_path {p i zp : ℕ} (m : Memory) (q : ℚ) (ph : 257<p) (buf : Sort.Record m (Sort.atRecord p i) (q,(zp : ℤ)))
    (src : m Sort.src.val=(p : ℤ)) (ix : m 228=(i : ℤ)) (lit : Literals m) :
    ∃ e, Physical (seqs readParts) m e ∧ SameOutside readRegs m e ∧ Rational.Pair e key.val q ∧ e vec.val=(zp : ℤ) := by
  let atKey := Sort.atRecord p i
  have high : 257<atKey := by dsimp [atKey,Sort.atRecord]; omega
  obtain ⟨b,begin,mb,pos⟩ := Sort.address_path 221 Sort.src 228 m p i src ix (by decide) (by decide)
  have raw := buf.bank high mb (by decide)
  obtain ⟨bc,score⟩ := Sort.fetch_score key 221 b atKey q high (by decide) pos (by decide) (by decide) ((mb 45 (by decide)).trans lit.2.1) raw.value
  let c := evalBlock (qread key 221) b
  let os : Ops := [.add addr 221 two,.load vec addr]
  let e := evalBlock os c
  have ce := evalBlock_frame (ops := os) (m := c) (d := ({48,136} : Finset ℕ)) (by simp [os,addr,vec,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have ptr : c 221=(atKey : ℤ) := (bc _ (by decide)).trans pos
  have tw : c 46=2 := (bc _ (by decide)).trans ((mb _ (by decide)).trans lit.2.2)
  have tag : c (atKey+2)=(zp : ℤ) := (bc _ (by simp [key]; omega)).trans raw.ptr
  have nat : ((atKey : ℤ)+2).toNat=atKey+2 := by omega
  have st := Physical.blockRun readKey b (by simp [readKey,qread,Named.Op.lower])
  have get : Physical (block readKey) b e := by simpa only [readKey,eval_append] using st
  exact ⟨e,begin.seq (get.seq (Physical.skip _)),((mb.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide)),
    keepPair ce (by decide) (by decide) score,by simp [e,os,addr,vec,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,tw,nat,tag] <;> omega⟩

def positiveParts : List Text := [coeffWidth vec widthZ,op (.const keep 1),times 211 212 number testMember,.ifPos keep save .skip]
def positiveRegs := membersRegs∪saveRegs∪insert widthZ.val (locals 67)∪{139}
def testRegs := readRegs∪positiveRegs
def testHeap (dp bp d : ℕ) := words dp d∪words (bp-d) d
def testWrites (dp bp d : ℕ) := testRegs∪testHeap dp bp d

theorem positive_path {m d p s bp zp dp : ℕ} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (v : Memory)
    (mat : BasisAt B p s v) (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ct : v number.val=(vs.length : ℤ)) (cand : v vec.val=(zp : ℤ)) (diffP : v diff.val=(dp : ℤ))
    (zH : 257<zp) (data : CoeffAt v zp z) (old : Packed v bp vs) (zBefore : zp+d≤dp) (above : dp+d+d≤bp)
    (wbV : v wb.val=(width B : ℤ)) (ref : Rational.Pair v key.val q) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let t := vs.foldlM (compareMember B (q,z)) true
    ∃ b, Physical (seqs positiveParts) v b ∧ SameOutside (positiveRegs∪testHeap dp bp d) v b ∧
      b accepted.val=(saveBase t.out bp d : ℤ) ∧ b number.val=((savedList t.out z vs).length : ℤ) ∧
      Packed b (saveBase t.out bp d) (savedList t.out z vs) ∧ Ledger b (ops+t.localOps) (max pk t.peak) := by
  intro t
  obtain ⟨a,measure,va,width⟩ := coeffWidth_path vec widthZ zp z v (by decide) (by decide) (by decide) (by decide) lit mat.columns cand data
  let e := a.update 139 1
  have on : Physical (op (.const keep 1)) a e := Physical.instruction _ _ (by simp [Named.Op.lower])
  let T := insert widthZ.val (locals 67)∪({139} : Finset ℕ)
  have ve : SameOutside T v e := (va.mono Finset.subset_union_left).update (Finset.mem_union_right _ (by decide) : 139∈T) 1
  have early : SameOutside {139} a e := (SameOutside.refl _ _).update (by decide : 139∈({139} : Finset ℕ)) 1
  have packed := old.keep ve (by
    intro i hit; have lo := (Finset.mem_Ico.mp hit).1
    exact fun w => by have := (Finset.mem_Ico.mp ((show T⊆Face.bankArea by decide) w)).2; omega)
  obtain ⟨f,loop,ef,keepF,bill⟩ := members_path B z q vs e (mat.keepBank ve (by decide) (by decide)) before hi (local_literals (ve.mono (by decide : T⊆locals 141)) lit)
    ((ve _ (by decide)).trans acceptedP) ((ve _ (by decide)).trans ct) ((ve _ (by decide)).trans cand) ((ve _ (by decide)).trans diffP)
    zH (data.keep (by decide : 256≤257) (ve.mono (by decide))) packed zBefore (by omega) ((ve _ (by decide)).trans wbV)
    ((early _ (by decide)).trans width) (keepPair ve (by decide) (by decide) ref) (by simp [e,keep]) ops pk (cash.keep ve (by decide) (by decide))
  let R₁ := T∪membersRegs
  have vf : SameOutside (R₁∪words dp d) v f := (ve.mono ((show T⊆R₁ by decide).trans Finset.subset_union_left)).trans
    (ef.mono (Finset.union_subset_union (by decide : membersRegs⊆R₁) (by rfl)))
  have regs (r : R) (free : r.val∉R₁) := vf r.val (Finset.notMem_union.mpr ⟨free,fun x => by have := r.isLt; have := (Finset.mem_Ico.mp x).1; omega⟩)
  have safe (i : ℕ) (high : 257 < i) (out : i<dp ∨ dp+d≤ i) : i∉R₁∪words dp d := Finset.notMem_union.mpr
    ⟨fun h => by have := (Finset.mem_Ico.mp ((show R₁⊆Face.bankArea by decide) h)).2; omega,
      fun h => by have := Finset.mem_Ico.mp h; omega⟩
  have rest := old.keep vf (by intro i hit; have lo := (Finset.mem_Ico.mp hit).1; exact safe i (by omega) (Or.inr (by omega)))
  have raw := data.untouched vf (by intro i; exact safe _ (by omega) (Or.inl (by have := i.isLt; omega)))
  obtain ⟨b,save,fb,loc,len,out⟩ := save_path f z vs t.out keepF ((regs accepted (by decide)).trans acceptedP)
    ((regs number (by decide)).trans ct) ((regs vec (by decide)).trans cand) (by omega) (by omega) (by omega) ((regs rank (by decide)).trans mat.columns)
    ⟨(regs 44 (by decide)).trans lit.1,(regs 45 (by decide)).trans lit.2.1,(regs 46 (by decide)).trans lit.2.2⟩ rest raw
  have endR (r : R) (free : r.val∉saveRegs) := fb r.val (Finset.notMem_union.mpr ⟨free,fun x => by have := r.isLt; have := (Finset.mem_Ico.mp x).1; omega⟩)
  exact ⟨_,measure.seq (on.seq (loop.seq (save.seq (Physical.skip _)))),
    (vf.mono (Finset.union_subset_union (by decide : R₁⊆positiveRegs) Finset.subset_union_left)).trans
      (fb.mono (Finset.union_subset_union (by decide : saveRegs⊆positiveRegs) Finset.subset_union_right)),loc,len,out,
    (endR ledger (by decide)).trans bill.1,(endR peak (by decide)).trans bill.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
