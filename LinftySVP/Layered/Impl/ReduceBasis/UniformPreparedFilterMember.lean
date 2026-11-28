import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterDifference
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMemberDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000

private def memberTest := qlt Filter.key metric .skip (op (.const Filter.keep 0))
private def memberArgs (q y : ℚ) : List (ℕ × ℤ) := [(144,q.num),(145,q.den),(108,y.num),(109,y.den)]

noncomputable def memberWords {m d} (B : Mat m d) (z x : Coeff d) (q : ℚ) (ops pk : ℕ) :=
  let y := (2:ℤ) • x-z
  let C := width B+zwidth z+zwidth x
  max (max (differenceWords x z) (originWords m d (width B+zwidth y)))
    (max (max (coeffWords x) C.size) (max (billBudget C ops pk).width
      (scalarTrace memberTest (registerImage (memberArgs q (C5.score B 0 y)))).2.width))

structure MemberIn {m d} (B : Mat m d) (z x : Coeff d) (q : ℚ) (p s bp i zp dp : ℕ) (old : Bool) (ops pk : ℕ) (v : Memory) : Prop where
  mat : BasisAt B p s v
  lit : Literals v
  accepted : v Filter.accepted.val=(bp:ℤ)
  index : v 211=(i:ℤ)
  cand : v Filter.vec.val=(zp:ℤ)
  diff : v Filter.diff.val=(dp:ℤ)
  candidateData : CoeffAt v zp z
  memberData : CoeffAt v (bp+i*d) x
  width : v wb.val=(C5.width B:ℤ)
  widthZ : v Filter.widthZ.val=(zwidth z:ℤ)
  key : Rational.Pair v Filter.key.val q
  keep : v Filter.keep.val=Layer.boolWord old
  cash : Ledger v ops pk

theorem filterMemberIn {m d p s bp i zp dp T X : ℕ} (B : Mat m d) (z x : Coeff d) (q : ℚ) (old : Bool) (ops pk : ℕ)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (zs : zp+d≤dp)
    (above : dp+d≤bp+i*d) (endAt : bp+i*d+d≤T) (hm : m≤T) (hd : d≤T) (hs : s≤T) (ixT : i≤T)
    (aw : T.size≤X) (num : memberWords B z x q ops pk≤X) :
    let res := Filter.compareMember B (q,z) old x
    FragmentIn Filter.testMember (Filter.memberRegs∪words dp d) (MemberIn B z x q p s bp i zp dp old ops pk)
      (fun u => u Filter.keep.val=Layer.boolWord res.out ∧ Ledger u (ops+res.localOps) (max pk res.peak))
      ⟨arithmeticFee (width B+zwidth z+zwidth x)/4-13,T,X⟩ := by
  intro res
  apply runWithSpec (fun v h => Filter.member_path B z x q v h.mat before hi h.lit h.accepted h.index h.cand h.diff
    h.candidateData h.memberData zs above h.width h.widthZ h.key old h.keep ops pk h.cash)
  intro w fit v h
  let y := (2:ℤ) • x-z
  let C := C5.width B+zwidth z+zwidth x
  let L := C5.width B+zwidth y
  let args := memberArgs q (C5.score B 0 y)
  change max (max (differenceWords x z) (originWords m d L)) (max (max (coeffWords x) C.size)
    (max (billBudget C ops pk).width (scalarTrace memberTest (registerImage args)).2.width))≤X at num
  have top : T≤w.hi := fit.1
  have wide : X≤(w.env 0).width := fit.2
  have cap : 257 ≤ T := by omega
  have rd (n : ℕ) (le : n≤T) : bits (n:ℤ)≤(w.env 0).width := (Nat.size_le_size le).trans (aw.trans wide)
  let os : Ops := [.mul aux 211 rank,.add Filter.member Filter.accepted aux]
  let a := evalBlock os v
  let W : Finset ℕ := {49,137}
  have va := evalBlock_frame (ops := os) (m := v) (d := W) (by simp [os,W,aux,Filter.member,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have vv : v 209=(bp:ℤ) := h.accepted
  have rankV : v 161=(d:ℤ) := h.mat.columns
  have safe : safeBlock w os v := by
    have prod : bits ((i:ℤ)*d) ≤ (w.env 0).width := by simpa only [Nat.cast_mul] using rd (i*d) (by omega)
    simp [os,aux,Filter.member,Filter.accepted,rank,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h.index,rankV,vv,prod,show addressBits i≤_ from rd i ixT,show addressBits d≤_ from rd d hd,
      show addressBits bp≤_ from rd bp (by omega)] <;> omega
  have ptr : a Filter.member.val=((bp+i*d:ℕ):ℤ) := by
    simp [a,os,Filter.member,Filter.accepted,aux,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,vv,h.index,rankV]
  have la := local_literals (va.mono (by decide : W ⊆ locals 138)) h.lit
  obtain ⟨b,k,vector,_,ab,diffVal⟩ := differenceIn x z hi (ReadableDuring.right above) (ReadableDuring.left zs) (Or.inr endAt)
    (Or.inr (by omega)) (by omega) aw (by omega) w fit a ⟨ptr,(va _ (by decide)).trans h.cand,(va _ (by decide)).trans h.diff,
      (va _ (by decide)).trans rankV,la,h.memberData.keep (by decide : 256≤257) (va.mono (by decide)),h.candidateData.keep (by decide : 256≤257) (va.mono (by decide))⟩
  let Rg := W∪vecTemps
  have vb : SameOutside (Rg∪words dp d) v b := (va.mono ((show W⊆Rg by decide).trans Finset.subset_union_left)).trans
    (ab.mono (Finset.union_subset_union (by decide : vecTemps⊆Rg) (by rfl)))
  have regs (i : R) (free : i.val∉Rg) := vb i.val (Finset.notMem_union.mpr ⟨free,fun x => by have lo := (Finset.mem_Ico.mp x).1; have := i.isLt; omega⟩)
  have mb := Height.keep_basis_below h.mat before hi vb (by decide) (by decide) (fun _ x => (Finset.mem_Ico.mp x).1)
  have lb := vector_literals hi ab la
  have layout : ScoreRoom m d p s dp T := ⟨cap,hm,hd,hs,fun i j => by have := before i j; omega,Or.inr (by omega)⟩
  obtain ⟨c,j,score,_,bc,comp⟩ := originIn B y p s dp T X L Filter.diff (by decide) layout aw (Nat.le_add_right ..) (Nat.le_add_left ..)
    (by omega) w fit b ⟨mb,diffVal,(regs Filter.diff (by decide)).trans h.diff,lb⟩
  have xB : CoeffAt b (bp+i*d) x := h.memberData.untouched vb (by intro j; exact Finset.notMem_union.mpr ⟨fun mem => by
    have := (Finset.mem_Ico.mp ((show Rg⊆Face.bankArea by decide) mem)).2; omega,fun mem => by have := (Finset.mem_Ico.mp mem).2; omega⟩)
  obtain ⟨e,l,meter,_,ce,wx⟩ := coeffWidthIn Filter.member 140 (bp+i*d) T X x (by decide) (by decide) (by decide) (by decide)
    cap (Or.inr endAt) aw (by omega) w fit c ⟨local_literals bc lb,(bc _ (by decide)).trans mb.columns,
      (bc _ (by decide)).trans ((outside_cursor hi ab Filter.member (by decide)).trans ptr),xB.keep (by decide : 110≤257) bc⟩
  let feeOps : Ops := [.add widthArg wb Filter.widthZ,.add widthArg widthArg 140]
  let f := evalBlock feeOps e
  have ef := evalBlock_frame (ops := feeOps) (m := e) (d := ({154}:Finset ℕ)) (by simp [feeOps,widthArg,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let small := locals 110∪insert 140 (locals 67)
  have be : SameOutside small b e := (bc.mono Finset.subset_union_left).trans (ce.mono Finset.subset_union_right)
  have ew : e 152=(C5.width B:ℤ) := (be _ (by decide)).trans ((regs wb (by decide)).trans h.width)
  have ez : e 138=(zwidth z:ℤ) := (be _ (by decide)).trans ((regs Filter.widthZ (by decide)).trans h.widthZ)
  change e 140=(zwidth x:ℤ) at wx
  have fee : f widthArg.val=(C:ℤ) := by
    simp [f,feeOps,widthArg,wb,Filter.widthZ,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ew,ez,wx,C]
  have costW (n : ℕ) (le : n≤C) : addressBits n ≤ (w.env 0).width := (Nat.size_le_size le).trans ((by omega : C.size≤X).trans wide)
  have ok : safeBlock w feeOps e := by
    have add : bits ((C5.width B:ℤ)+zwidth z) ≤ (w.env 0).width := by
      simpa only [Nat.cast_add] using (show bits ((C5.width B+zwidth z:ℕ):ℤ) ≤ _ from costW _ (by dsimp [C]; omega))
    simp [feeOps,widthArg,wb,Filter.widthZ,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,ew,ez,wx,add,costW (C5.width B) (by dsimp [C]; omega),costW (zwidth z) (by dsimp [C]; omega),
      costW (zwidth x) (by dsimp [C]; omega)] <;> omega
  let G := small∪({154}:Finset ℕ)
  have bf : SameOutside G b f := (be.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
  obtain ⟨g,kg,charge,_,fg,_⟩ := chargeIn C ops pk w ⟨cap.trans top,(by omega : (billBudget C ops pk).width≤X).trans wide⟩ f
    ⟨fee,((Ledger.mk ((regs ledger (by decide)).trans h.cash.1) ((regs peak (by decide)).trans h.cash.2)).keep bf (by decide) (by decide)),
      local_literals (bf.mono (by decide : G⊆locals 155)) lb⟩
  let F := G∪billWrites
  have bg : SameOutside F b g := (bf.mono Finset.subset_union_left).trans (fg.mono Finset.subset_union_right)
  have oldKey : Rational.Pair b 144 q := ⟨(regs 144 (by decide)).trans h.key.num,(regs 145 (by decide)).trans h.key.den⟩
  have key := keepPair bg (by decide) (by decide) oldKey
  have cmp := keepPair fg (by decide) (by decide) (keepPair ef (by decide) (by decide) (keepPair ce (by decide) (by decide) comp))
  have pins : ∀ rz ∈ args, g rz.1=rz.2 := by
    simp only [args,memberArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨key.num, key.den, cmp.num, cmp.den⟩
  have chk : (UniformVEnum.Scalar.check memberTest (registerKeys args)).isSome=true := by
    change (UniformVEnum.Scalar.check memberTest {144,145,108,109}).isSome=true; decide
  obtain ⟨u,ku,compare⟩ := scalar_run memberTest _ g _ chk (agreeImage args pins) w (cap.trans top)
    ((by omega : (scalarTrace memberTest (registerImage args)).2.width≤X).trans wide)
  have path : Steps w Filter.testMember v u _ := (Steps.block os safe).seq (vector.seq (score.seq (meter.seq
    ((Steps.block feeOps ok).seq (charge.seq (compare.seq (Steps.skip _ _)))))))
  have debit := Filter.member_debit B z x v h.mat before hi h.lit h.accepted h.index h.cand h.diff h.candidateData h.memberData zs above
  rw [Executed.of_steps path] at debit
  exact ⟨_,_,path,by change _ ≤ arithmeticFee (C5.width B+zwidth z+zwidth x)/4-13; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
