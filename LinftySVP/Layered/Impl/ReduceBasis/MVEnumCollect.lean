import LinftySVP.Layered.Impl.ReduceBasis.MVEnumAppend

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def collectStep := seqs [Slots.entry 150 148,op (.load flag 150),.ifPos flag appendText .skip]
def collectBodyRegs := insert 150 appendRegs
def collectRegs := cursors 148 149 ∪ collectBodyRegs

/-- Execute one slot visit, with an additional conclusion certified from its
empty or occupied branch. The loop invariant describes the packed prefix. -/
theorem collect_step {d} (A : Table d) (tb out : ℕ) (v : Memory) (tab : Slots.At A tb v)
    (sep : tb+A.size*(d+1)≤out) (tbReg : v table.val=(tb : ℤ)) (outReg : v output.val=(out : ℤ))
    (dim : v rank.val=(d : ℤ)) (lit : Literals v) (i : Fin A.size) (a : Memory)
    (h : SameOutside (collectRegs ∪ words out (A.size*d)) v a ∧
      a length.val=((emitted A i.val).length : ℤ) ∧ Packed a out (emitted A i.val))
    (ix : a 148=(i.val : ℤ)) (oneV : a 45=1) (P : Prop)
    (vacant : ∀ {b c}, Physical (Slots.entry 150 148) a b → Physical (op (.load flag 150)) b c →
      (¬0 < c flag.val) → P)
    (occupied : ∀ {b c u} (k : ℕ) (z : Coeff d),
      Physical (Slots.entry 150 148) a b → Physical (op (.load flag 150)) b c →
      0 < c flag.val → 257<k → k+1+d≤out → CoeffAt c (k+1) z → Packed c out (emitted A i.val) →
      c 150=(k : ℤ) → c output.val=(out : ℤ) → c length.val=((emitted A i.val).length : ℤ) →
      c rank.val=(d : ℤ) → Literals c → Physical appendText c u → P) :
    ∃ u, Physical collectStep a u ∧ SameOutside (collectBodyRegs ∪ words out (A.size*d)) a u ∧
      (SameOutside (collectRegs ∪ words out (A.size*d)) v u ∧
        u length.val=((emitted A (i.val+1)).length : ℤ) ∧ Packed u out (emitted A (i.val+1))) ∧ P := by
  let D := collectRegs ∪ words out (A.size*d)
  let W := collectBodyRegs ∪ words out (A.size*d)
  have ph := tab.above
  have oh : 257<out := by omega
  have reg (r : R) (free : r.val∉collectRegs) : r.val∉D := by have := r.isLt; simp [D,words,free]; omega
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  let L := emitted A i.val
  let k := Slots.atIndex tb d i.val
  have low : tb≤k := Nat.le_add_right ..
  have last := (Finset.mem_Ico.mp (Slots.member tb i (Nat.le_refl d))).2
  have endK : k+1+d≤out := by omega
  have tableA := tab.untouched h.1 (by
    intro j mem
    have g := Finset.mem_Ico.mp mem
    have no : j∉collectRegs := fun x => by have := (show collectRegs⊆Face.bankArea by decide) x; simp [Face.bankArea] at this; omega
    simp [words,no]; omega)
  obtain ⟨b,addr,ab,ptr⟩ := Slots.entry_path tb d i.val a 150 148 (by decide)
    ((h.1 _ (reg table (by decide))).trans tbReg) ((h.1 _ (reg rank (by decide))).trans dim) ix oneV
  let op' : I := .load flag 150
  let c := (op'.lower bank 0).eval b false
  have label := Physical.instruction op' b (by simp [op',Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let R : Finset ℕ := {47,48,150}
  have ac : SameOutside R a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have rc : SameOutside D v c := h.1.trans (ac.mono ((show R⊆collectRegs by decide).trans Finset.subset_union_left))
  have old := (tableA.keep ac (by decide)).entries i
  have keyC := Pop.slot_tag old
  have baddr : b 150=(k : ℤ) := ptr
  have tag : c flag.val=Pop.tag A[i] := by
    have eq := bc k (by simp; omega)
    simpa [c,op',flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,baddr] using eq.symm.trans keyC
  have listC : Packed c out L := h.2.2.keep ac (by
    intro j hj; have lo := (Finset.mem_Ico.mp hj).1; simp [R]; omega)
  have lenC := (ac length.val (by decide)).trans h.2.1
  have countBound : L.length ≤ i.val := emitted_bound A i.val
  cases event : A[i] with
  | none =>
    have off : ¬0 < c flag.val := by norm_num [tag,event,Pop.tag]
    have ret := Physical.no (r := flag) (a := appendText) off (Physical.skip c)
    have cf := (SameOutside.refl ({ctl} : Finset ℕ) c).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have rest : emitted A (i.val+1)=L := by rw [emitted_next,event]; simp [L]
    have af : SameOutside W a (c.update ctl 1) := (ac.mono ((show R⊆collectBodyRegs by decide).trans Finset.subset_union_left)).update
      (Finset.mem_union_left _ (by decide) : ctl∈W) 1
    refine ⟨_,addr.seq (label.seq (ret.seq (Physical.skip _))),af,
      ⟨h.1.trans (af.mono sub),rest ▸ (cf _ (by decide)).trans lenC,?_⟩,vacant addr label off⟩
    rw [rest]; exact listC.keep cf (by intro j hj; have lo := (Finset.mem_Ico.mp hj).1; simp [show ctl=256 from rfl]; omega)
  | some entry =>
    obtain ⟨z,pendingTag⟩ := entry
    rw [event] at old
    have on : 0 < c flag.val := by cases pendingTag <;> norm_num [tag,event,Pop.tag]
    have vec : CoeffAt c (k+1) z := Or.inr ⟨by omega,old.2⟩
    have lc : Literals c := ⟨(rc _ (reg 44 (by decide))).trans lit.1,(rc _ (reg 45 (by decide))).trans lit.2.1,
      (rc _ (reg 46 (by decide))).trans lit.2.2⟩
    have highK : 257<k := by omega
    have ptrC := (bc _ (by decide : 150∉({47} : Finset ℕ))).trans ptr
    have outC := (rc _ (reg output (by decide))).trans outReg
    have rankC := (rc _ (reg rank (by decide))).trans dim
    obtain ⟨u,add,cu,lenU,list⟩ := append_path k out z L c highK endK vec listC ptrC outC lenC rankC lc
    have lcap := Nat.mul_le_mul_right d (show L.length+1≤A.size by have := i.isLt; omega)
    rw [Nat.succ_mul] at lcap
    have scope : words (out+L.length*d) d⊆words out (A.size*d) := by intro j hj; simp [words] at hj ⊢; omega
    have au : SameOutside W a u := (ac.mono ((show R⊆collectBodyRegs by decide).trans Finset.subset_union_left)).trans
      (cu.mono (Finset.union_subset_union (Finset.subset_insert ..) scope))
    have rest : emitted A (i.val+1)=L++[z] := by rw [emitted_next,event]; rfl
    refine ⟨u,addr.seq (label.seq ((Physical.yes (r := flag) (b := (.skip : Text)) on add).seq (Physical.skip _))),
      au,⟨h.1.trans (au.mono sub),?_,rest ▸ list⟩,
      occupied k z addr label on highK endK vec listC ptrC outC lenC rankC lc add⟩
    simpa [rest] using lenU

theorem collect_path {d} (A : Table d) (tb out : ℕ) (v : Memory) (tab : Slots.At A tb v)
    (sep : tb+A.size*(d+1)≤out) (tbReg : v table.val=(tb : ℤ)) (outReg : v output.val=(out : ℤ))
    (dim : v rank.val=(d : ℤ)) (n : v slots.val=(A.size : ℤ)) (lit : Literals v) :
    ∃ u, Physical collect v u ∧ SameOutside (collectRegs ∪ words out (A.size*d)) v u ∧
      u length.val=((tableValues A).length : ℤ) ∧ Packed u out (tableValues A) := by
  let D := collectRegs ∪ words out (A.size*d)
  let W := collectBodyRegs ∪ words out (A.size*d)
  let Inv (k : ℕ) (a : Memory) := SameOutside D v a ∧ a length.val=((emitted A k).length : ℤ) ∧ Packed a out (emitted A k)
  have oh : 257<out := by have := tab.above; omega
  have reg (r : R) (free : r.val∉collectRegs) : r.val∉D := by have := r.isLt; simp [D,words,free]; omega
  have ctr : cursors 148 149⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 148 149) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (fr.mono ctr),(fr _ (by decide)).trans h.2.1,h.2.2.keep fr (by
      intro i hi; have lo := (Finset.mem_Ico.mp hi).1; simp [cursors,show ctl=256 from rfl]; omega)⟩
  have each (i : Fin A.size) (a : Memory) (h : Inv i.val a) (ix : a 148=(i.val : ℤ))
      (_ : a 149=((A.size-i.val : ℕ) : ℤ)) (oneV : a 45=1) :
      ∃ b, Physical collectStep a b ∧ SameOutside W a b ∧ Inv (i.val+1) b := by
    obtain ⟨b,run,frame,post,_⟩ := collect_step A tb out v tab sep tbReg outReg dim lit i a h ix oneV True
      (by intros; trivial) (by intros; trivial)
    exact ⟨b,run,frame,post⟩
  let a := v.update 199 0
  have start : Physical (op (.const length 0)) v a := Physical.instruction _ _ (by simp [Named.Op.lower])
  have init : Inv 0 a := ⟨(SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) _,by simp [a,length,emitted],
    by intro i; exact Fin.elim0 i⟩
  have free (i : ℕ) (e : i=148 ∨ i=149 ∨ i=45) : i∉W := by
    rcases e with rfl|rfl|rfl <;> simp [W,collectBodyRegs,appendRegs,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
  obtain ⟨u,run,_,q⟩ := times_path 148 149 slots collectStep A.size Inv W (by decide) (by decide) (by decide) (by decide)
    (free 148 (by simp)) (free 149 (by simp)) (free 45 (by simp)) stable each a init
    ((init.1 _ (reg slots (by decide))).trans n) ((init.1 _ (reg zero (by decide))).trans lit.1) ((init.1 _ (reg one (by decide))).trans lit.2.1)
  exact ⟨u,start.seq (run.seq (Physical.skip _)),q.1,by simpa using q.2.1,by simpa using q.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
