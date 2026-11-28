import LinftySVP.Layered.Impl.ReduceBasis.MVLayerProbe
import LinftySVP.Layered.Impl.ReduceBasis.MVKeyAndMarkDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26

theorem origin_count {m d} (B : Mat m d) (z : Coeff d) (zr : R) {p s zp v}
    (mat : BasisAt B p s v) (vec : CoeffAt v zp z) (ptr : v zr.val=(zp : ℤ)) (lit : Literals v) (zh : 110≤zr.val)
    (W : ℕ) (wb : width B≤W) (wz : zwidth z≤W) : Executed.count (scoreCode zero zr) v ≤ scoreTime m d W := by
  apply score_count B 0 z zero zr ⟨mat,Or.inl ⟨rfl,rfl⟩,vec,lit.1,ptr,lit⟩ (Or.inr rfl) zh W wb wz
  intro i
  change Rational.Width 0 W
  exact width_mono (show Rational.Width 0 1 from ⟨by decide,by decide⟩) (by unfold C5.width at wb; omega)

namespace Layer
set_option maxRecDepth 10000

private theorem old_count {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z w : Coeff d) (k : ℕ)
    (high : 257<k) (ptr : a Relax.slot.val=(k : ℤ)) (vecZ : CoeffAt a dp z) (vecW : CoeffAt a (k+1) w)
    (K : ℕ) (baseW : C5.width B≤K) (newW : zwidth z≤K) (oldW : zwidth w≤K) :
    Executed.count (seqs oldParts) a ≤ 10+SlideMemory.vectorFee d K+2*scoreTime m d K := by
  let move := Named.Op.add Relax.old Relax.slot one
  let b := (move.lower bank 0).eval a false
  have first := Physical.instruction move a (by simp [move,Named.Op.lower])
  have ab : SameOutside {190} a b := (SameOutside.refl _ _).update (by decide : 190∈({190} : Finset ℕ)) _
  have bp : b 190=((k+1 : ℕ) : ℤ) := by
    change a 192=(k : ℤ) at ptr
    simp [b,move,Relax.old,Relax.slot,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,h.literals.2.1]
  have all {E : Finset ℕ} (incl : E⊆insertRegs) : E⊆scratchWrites dp d := incl.trans Finset.subset_union_left
  have hb := h.keep (ab.mono (all (by decide)))
  obtain ⟨c,width,bc,prior⟩ := coeffWidth_path Relax.old Relax.oldWidth (k+1) w b (by decide) (by decide) (by decide) (by decide)
    hb.literals hb.matrix.columns bp (vecW.bank ab (by decide))
  let E : Finset ℕ := {190,193} ∪ locals 110
  have ac : SameOutside E a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono (all (by decide)))
  obtain ⟨e,sc,ce,zq⟩ := origin_score_path B z joined hc.matrix (vecZ.bank ac (by decide)) hc.dest hc.literals (by decide)
  let os := qmov Relax.q metric
  let g := evalBlock os e
  have copy := Physical.blockRun os e (by simp [os,qmov,mov,Named.Op.lower])
  have eg := evalBlock_frame (ops := os) (m := e) (d := ({188,189} : Finset ℕ)) (by
    simp [os,Relax.q,qmov,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let G := E∪({188,189} : Finset ℕ)
  have ag : SameOutside G a g := ((ac.trans (ce.mono (by decide))).mono Finset.subset_union_left).trans (eg.mono Finset.subset_union_right)
  have hg := h.keep (ag.mono (all (by decide)))
  have addr := (eg 190 (by decide)).trans ((ce _ (by decide)).trans ((bc _ (by decide)).trans bp))
  obtain ⟨u,other,gu,wq⟩ := origin_score_path B w Relax.old hg.matrix (vecW.bank ag (by decide)) addr hg.literals (by decide)
  obtain ⟨_,cmp,comp⟩ := straight_count (t := Relax.compareOld) (n := 7) rfl u
  have wc := coeffWidth_count Relax.old Relax.oldWidth (k+1) w b (by decide) (by decide) (by decide) (by decide)
    hb.literals hb.matrix.columns bp (vecW.bank ab (by decide))
  have price : SlideMemory.vectorFee d (zwidth w) ≤ SlideMemory.vectorFee d K := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr
  have zc := origin_count B z joined hc.matrix (vecZ.bank ac (by decide)) hc.dest hc.literals (by decide) K baseW newW
  have oc := origin_count B w Relax.old hg.matrix (vecW.bank ag (by decide)) addr hg.literals (by decide) K baseW oldW
  change Physical (op move) a b at first
  let fin := cmp.seq (Physical.skip _)
  let afterOld := other.seq fin
  let afterCopy := copy.seq afterOld
  let afterZ := sc.seq afterCopy
  change Executed.count (.seq (op move) (.seq (coeffWidth Relax.old Relax.oldWidth) (.seq (scoreCode zero joined)
    (.seq (block os) (.seq (scoreCode zero Relax.old) (.seq Relax.compareOld .skip)))))) a ≤ _
  rw [Executed.seq first (width.seq afterZ),Executed.seq width afterZ,Executed.seq sc afterCopy,Executed.seq copy afterOld,
    Executed.seq other fin,Executed.seq cmp (Physical.skip _),Executed.skip,Executed.atom _ _ (by simp [move,Named.Op.lower]),
    Executed.block os _ (by simp [os,qmov,mov,Named.Op.lower])]
  change 1+(_+(_+(2+(_+(_+0))))) ≤ _; omega

private theorem probe_count {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d) (j : Fin A.size)
    (vec : CoeffAt a dp z) (ix : a Relax.key.val=(j.val : ℤ)) (enabled : a 194=1)
    (K : ℕ) (baseW : C5.width B≤K) (newW : zwidth z≤K) (oldW : Relax.priorWidth A[j]≤K) :
    Executed.count probe a ≤ 15+SlideMemory.vectorFee d K+2*scoreTime m d K := by
  let k := Slots.atIndex tb d j.val
  have high : 257 < k := by dsimp [k,Slots.atIndex]; have := h.stored.above; omega
  obtain ⟨b,loc,ab,pb⟩ := Slots.entry_path tb d j.val a Relax.slot Relax.key (by decide) h.tablePtr h.matrix.columns ix h.literals.2.1
  let op' : I := .load flag Relax.slot
  let c := (op'.lower bank 0).eval b false
  have fetch := Physical.instruction op' b (by simp [op',Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let early : Finset ℕ := {47,48,192}
  have ac : SameOutside early a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono ((show early⊆insertRegs by decide).trans Finset.subset_union_left))
  have old := hc.stored.entries j
  have bp : b 192=(k : ℤ) := pb
  have kept : b k=a k := ab _ (by simp [Relax.slot]; omega)
  have tag : c flag.val=Pop.tag A[j] := by
    simp [c,op',flag,Relax.slot,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bp,kept,k,Pop.slot_tag (h.stored.entries j)]
  have pc : c Relax.slot.val=(k : ℤ) := (bc _ (by decide)).trans pb
  have locC := Executed.straight_bound loc (k := 3) rfl
  change Physical (op op') b c at fetch
  let branch := Named.Stmt.ifPos flag (seqs oldParts) .skip
  have branchCost : ∃ u, Physical branch c u ∧ Executed.count branch c≤11+SlideMemory.vectorFee d K+2*scoreTime m d K := by
    cases eq : A[j] with
    | none =>
      have off : ¬0<c flag.val := by norm_num [tag,eq,Pop.tag]
      refine ⟨_,Physical.no off (Physical.skip _),?_⟩
      change Executed.count (.ifPos flag (seqs oldParts) .skip) c ≤ _
      rw [Executed.no off (Physical.skip c),Executed.skip]; omega
    | some e =>
      obtain ⟨w,b'⟩ := e
      rw [eq] at old oldW
      have on : 0<c flag.val := by cases b' <;> norm_num [eq,tag,Pop.tag]
      have vecW : CoeffAt c (k+1) w := Or.inr ⟨by omega,old.2⟩
      have vecZ := vec.bank ac (by decide)
      obtain ⟨u,run,_,_,_⟩ := old_path hc z w k high pc vecZ vecW ((ac _ (by decide)).trans enabled)
      have paid := old_count hc z w k high pc vecZ vecW K baseW newW oldW
      refine ⟨_,Physical.yes on run,?_⟩
      change Executed.count (.ifPos flag (seqs oldParts) .skip) c ≤ _
      rw [Executed.yes on run]; omega
  obtain ⟨u,run,cost⟩ := branchCost
  change Executed.count (.seq (Slots.entry Relax.slot Relax.key) (.seq (op op') (.seq branch .skip))) a ≤ _
  rw [Executed.seq loc (fetch.seq (run.seq (Physical.skip _))),Executed.seq fetch (run.seq (Physical.skip _)),
    Executed.seq run (Physical.skip _),Executed.skip,Executed.atom _ _ (by simp [op',Named.Op.lower])]; omega

theorem decision_count {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d) (j : ℕ)
    (vec : CoeffAt a dp z) (ix : a Relax.key.val=(j : ℤ)) (K : ℕ) (baseW : C5.width B≤K)
    (newW : zwidth z≤K) (oldW : Relax.priorWidth A[j]?.join≤K) :
    Executed.count (seqs probeParts) a ≤ 19+SlideMemory.vectorFee d K+2*scoreTime m d K := by
  let os : Ops := [.const Relax.oldWidth 0,.const Relax.improve 1]
  let b := evalBlock os a
  have init := Physical.blockRun os a (by simp [os,Named.Op.lower])
  have ab := evalBlock_frame (ops := os) (m := a) (d := ({193,194} : Finset ℕ)) (by
    simp [os,Relax.oldWidth,Relax.improve,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let op' : I := .sub flag slots Relax.key
  let c := (op'.lower bank 0).eval b false
  have test := Physical.instruction op' b (by simp [op',Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let R : Finset ℕ := {47,193,194}
  have ac : SameOutside R a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have n : b 187=(A.size : ℤ) := (ab _ (by decide)).trans h.count
  have k : b 191=(j : ℤ) := (ab _ (by decide)).trans ix
  have guard : c flag.val=(A.size : ℤ)-j := by simp [c,op',slots,Relax.key,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,n,k]
  have cw : c 193=0 := (bc _ (by decide)).trans (by simp [b,os,Relax.oldWidth,Relax.improve,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  have cb : c 194=1 := (bc _ (by decide)).trans (by simp [b,os,Relax.oldWidth,Relax.improve,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  change Physical (op op') b c at test
  let branch := Named.Stmt.ifPos flag probe (op (.const Relax.improve 0))
  have bcst : ∃ u, Physical branch c u ∧ Executed.count branch c≤16+SlideMemory.vectorFee d K+2*scoreTime m d K := by
    by_cases ok : j<A.size
    · let i : Fin A.size := ⟨j,ok⟩
      have hc := h.keep (ac.mono ((show R⊆insertRegs by decide).trans Finset.subset_union_left))
      have vc := vec.bank ac (by decide)
      have kc : c Relax.key.val=(i.val : ℤ) := (ac _ (by decide)).trans ix
      have oldC : Relax.priorWidth A[i]≤K := by simpa [Array.getElem?_eq_getElem ok,i] using oldW
      obtain ⟨u,run,_,_,_,_⟩ := probe_path hc z i vc kc cw cb
      have pc := probe_count hc z i vc kc cb K baseW newW oldC
      have on : 0<c flag.val := by rw [guard]; omega
      refine ⟨_,Physical.yes on run,?_⟩
      change Executed.count (.ifPos _ _ _) _ ≤ _
      rw [Executed.yes on run]; omega
    · have off : ¬0<c flag.val := by rw [guard]; omega
      obtain ⟨_,set,sc⟩ := straight_count (t := op (.const Relax.improve 0)) (n := 1) rfl c
      refine ⟨_,Physical.no off set,?_⟩
      change Executed.count (.ifPos _ _ _) _ ≤ _
      rw [Executed.no off set]; omega
  obtain ⟨_,chosen,cost⟩ := bcst
  have choose := test.seq chosen
  change Executed.count (.seq (block os) (.seq (.seq (op op') branch) .skip)) a ≤ _
  rw [Executed.seq init (choose.seq (Physical.skip _)),Executed.seq choose (Physical.skip _),Executed.seq test chosen,
    Executed.skip,Executed.block os _ (by simp [os,Named.Op.lower]),Executed.atom _ _ (by simp [op',Named.Op.lower])]
  change 2+(1+_+0)≤_; omega

end Layer
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
