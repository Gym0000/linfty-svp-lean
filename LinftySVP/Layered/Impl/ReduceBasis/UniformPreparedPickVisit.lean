import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickChoose
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3
import LinftySVP.Layered.Impl.ReduceBasis.MVPickDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Selection
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedPick (PickIn Bounded)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

noncomputable def visitWords {m d} (B : Mat m d) (z : Coeff d) (x : Run (Pick.Acc d)) :=
  max (originWords m d (width B+zwidth z)) (max (priceWords z (width B) x.localOps x.peak) (chooseWords x.out (C5.score B 0 z)))

theorem visitIn {m d p s vp T X : ℕ} (B : Mat m d) (V : List (Coeff d)) (i : Fin V.length) (x : Run (Pick.Acc d))
    (hd : 0<d) (hi : 257<vp) (geo : ScoreRoom m d p s 0 T) (endAt : vp+V.length*d≤T)
    (aw : T.size≤X) (words : visitWords B V[i] x≤X) :
    FragmentIn Pick.step Pick.visitWrites (fun u => (PickIn B V p s vp u ∧ Pick.Chosen u x.out ∧ Bounded vp d V.length u) ∧
      Ledger u x.localOps x.peak ∧ u 148=(i.val:ℤ))
      (fun v => Bounded vp d V.length v ∧ Pick.Chosen v (x >>= fun a => Pick.action B a V[i]).out ∧
        Ledger v (x >>= fun a => Pick.action B a V[i]).localOps (x >>= fun a => Pick.action B a V[i]).peak)
      ⟨arithmeticFee (width B+zwidth V[i]),T,X⟩ := by
  apply runWithSpec (SlideMemory.PhysicalRule.uniform (UniformPreparedPick.stepU B V p s vp hi i x))
  rintro w fit v ⟨input,cash,ix⟩
  let z := V[i]
  let c := vp+i.val*d
  let q := C5.score B 0 z
  let L := width B+zwidth z
  change max (originWords m d L) (max (priceWords z (width B) x.localOps x.peak) (chooseWords x.out q))≤X at words
  have one := Nat.mul_le_mul_right d i.isLt
  have iv := Nat.le_mul_of_pos_right i.val hd
  have roomC : c+d≤T := by dsimp [c]; rw [Nat.succ_mul] at one; omega
  have g : ScoreRoom m d p s c T := ⟨geo.bank,geo.rows,geo.columns,geo.stride,geo.cells,Or.inr roomC⟩
  have bankRoom := geo.bank.trans fit.1
  have atW (v : ℕ) (le : v≤T) : addressBits v≤(w.env 0).width := (Nat.size_le_size le).trans (aw.trans fit.2)
  let os : Ops := [.mul aux 148 rank,.add Pick.candidate facets aux]
  let a := evalBlock os v
  have dim : v 161=(d:ℤ) := input.1.basisAt.columns
  have fac : v 166=(vp:ℤ) := input.1.fac
  have active : safeBlock w os v := by
    have mulW : bits ((i.val:ℤ)*d)≤(w.env 0).width := by
      rw [← Int.natCast_mul]
      exact atW (i.val*d) (by omega)
    simp [os,aux,Pick.candidate,rank,facets,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
      operands,Finsupp.update_apply,ix,dim,fac,mulW,atW i.val (by omega),atW d geo.columns,atW vp (by omega)] <;> omega
  have va : SameOutside ({49,147}:Finset ℕ) v a := evalBlock_frame (by
    simp [os,aux,Pick.candidate,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have cp : a Pick.candidate.val=(c:ℤ) := by
    simp [a,c,os,aux,Pick.candidate,rank,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,dim,fac]
  have data := input.1.keep va (by decide) (by decide)
  obtain ⟨b,j,score,_,ab,val⟩ := originIn B z p s c T X L Pick.candidate (by decide) g aw (Nat.le_add_right ..)
    (Nat.le_add_left ..) (by omega) w fit a ⟨data.basisAt,data.vecs i,cp,data.lit⟩
  let F := ({49,147}:Finset ℕ) ∪ locals 110
  have vb : SameOutside F v b := (va.mono Finset.subset_union_left).trans (ab.mono Finset.subset_union_right)
  have db := input.1.keep vb (by decide) (by decide)
  obtain ⟨e,l,bill,_,be,billed⟩ := pricedCandidate z (width B) x.localOps x.peak roomC geo.bank aw (by omega)
    w fit b ⟨db.vecs i,(ab _ (by decide)).trans cp,db.basisAt.columns,db.wid,db.lit,cash.keep vb (by decide) (by decide)⟩
  let G := F∪MV.priceRegs (139:R)
  have ve : SameOutside G v e := (vb.mono Finset.subset_union_left).trans (be.mono Finset.subset_union_right)
  have later := UniformPreparedPick.keepK input ve (by decide) (by decide)
  obtain ⟨u,k,choose⟩ := choiceRun x.out q later.2.1 later.2.2 ((be _ (by decide)).trans ((ab _ (by decide)).trans cp))
    (keepPair be (by decide) (by decide) val) later.1.lit.1 endAt (by omega) aw (by omega) bankRoom fit.2
  have tail := appendSteps (xs:=pricedCoefficient Pick.candidate 139) (ys:=[Pick.choose]) bill (choose.seq (Steps.skip _ _))
  have path : Steps w Pick.step v u _ := (Steps.block os active).seq (score.seq tail)
  have paid := Pick.visit_debit B z hd input.1.basisAt input.1.lit ix input.1.fac hi (input.1.vecs i)
  rw [Executed.of_steps path] at paid
  exact ⟨_,_,path,by change _≤arithmeticFee (width B+zwidth z); omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Selection
