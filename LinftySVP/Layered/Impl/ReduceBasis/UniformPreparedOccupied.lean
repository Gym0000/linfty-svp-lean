import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedCoeffMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChoice

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 10000

private def scoreArgs (x : ℚ) : List (ℕ × ℤ) := [(44,0),(108,x.num),(109,x.den)]
private def compareArgs (x y : ℚ) : List (ℕ × ℤ) := [(188,x.num),(189,x.den),(108,y.num),(109,y.den)]

noncomputable def occupiedWords {m d} (B : Mat m d) (z old : Coeff d) :=
  let L := width B+zwidth z+zwidth old
  let x := C5.score B 0 z
  let y := C5.score B 0 old
  max (max (coeffWords old) (originWords m d L)) (max (blockWords (qmov Relax.q metric) (scoreArgs x))
    (scalarTrace Relax.compareOld (registerImage (compareArgs x y))).2.width)

/-- Both scores on an occupied slot use the same table and matrix. Its
tag, pointer and contents have already been selected by the real probe. -/
theorem occupiedRun {m d p s tb dp T X : ℕ} {B : Mat m d} {A : Table d} {a : Memory}
    (h : Layer.TableInput B A p s tb dp a) (z old : Coeff d) (k : ℕ) (high : 257<k) (ptr : a Relax.slot.val=(k:ℤ))
    (vz : CoeffAt a dp z) (vo : CoeffAt a (k+1) old) (room : ScoreRoom m d p s dp T)
    (endAt : k+1+d≤T) (addrW : T.size≤X) (wide : occupiedWords B z old≤X) (win : Window)
    (top : T≤win.hi) (width : X≤(win.env 0).width) :
    ∃ u n, Steps win (seqs Layer.oldParts) a u n := by
  let L := C5.width B+zwidth z+zwidth old
  let x := C5.score B 0 z
  let cs := compareArgs x (C5.score B 0 old)
  change max (max (coeffWords old) (originWords m d L)) (max (blockWords (qmov Relax.q metric) (scoreArgs x))
    (scalarTrace Relax.compareOld (registerImage cs)).2.width) ≤ X at wide
  have cap := room.bank.trans top
  have rd (j : ℕ) (lim : j≤T) : bits (j:ℤ) ≤ (win.env 0).width := (Nat.size_le_size lim).trans (addrW.trans width)
  let op' : I := .add Relax.old Relax.slot one
  let b := (op'.lower bank 0).eval a false
  change a 192=(k:ℤ) at ptr
  have safe : safeOp win a (op'.lower bank 0) := by
    simp [op',Relax.old,Relax.slot,one,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ptr,h.literals.2.1,
      show addressBits k≤_ from rd k (by omega),show bits (1:ℤ)≤_ from rd 1 (by omega)] <;> omega
  have first := Steps.atom op' (by simp [op',Named.Op.lower]) safe
  have ab : SameOutside {190} a b := (SameOutside.refl _ _).update (by decide : 190∈({190}:Finset ℕ)) _
  have bp : b 190=((k+1:ℕ):ℤ) := by
    simp [b,op',Relax.old,Relax.slot,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,h.literals.2.1]
  have all {E : Finset ℕ} (incl : E⊆Layer.insertRegs) : E⊆Layer.scratchWrites dp d := incl.trans Finset.subset_union_left
  have hb := h.keep (ab.mono (all (by decide)))
  obtain ⟨c,j,meter,_,bc,_⟩ := coeffWidthIn Relax.old Relax.oldWidth (k+1) T X old (by decide) (by decide)
    (by decide) (by decide) room.bank (Or.inr endAt) addrW (by omega) win ⟨top,width⟩ b
    ⟨hb.literals,hb.matrix.columns,bp,vo.bank ab (by decide)⟩
  let E : Finset ℕ := {190,193} ∪ locals 110
  have ac : SameOutside E a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono (all (by decide)))
  have limB : C5.width B≤L := by dsimp [L]; omega
  have limZ : zwidth z≤L := by dsimp [L]; omega
  obtain ⟨e,kz,newScore,_,ce,zq⟩ := originIn B z p s dp T X L Layer.joined (by decide) room addrW limB limZ (by omega)
    win ⟨top,width⟩ c ⟨hc.matrix,vz.bank ac (by decide),hc.dest,hc.literals⟩
  let os := qmov Relax.q metric
  let g := evalBlock os e
  have le := local_literals ce hc.literals
  have pins : ∀ rz ∈ scoreArgs x, e rz.1=rz.2 := by
    simp only [scoreArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨le.1, zq.num, zq.den⟩
  have move := scalarBlockRun os (scoreArgs x) e (by
    change (UniformVEnum.Scalar.check (block (qmov Relax.q metric)) {44,108,109}).isSome=true; decide)
    (by simp [os,qmov,mov,Named.Op.lower]) pins win cap ((by dsimp only [os]; omega : blockWords os (scoreArgs x)≤X).trans width)
  have eg := evalBlock_frame (ops := os) (m := e) (d := ({188,189}:Finset ℕ)) (by
    simp [os,Relax.q,qmov,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let G := E ∪ ({188,189}:Finset ℕ)
  have ag : SameOutside G a g := ((ac.trans (ce.mono (by decide))).mono Finset.subset_union_left).trans (eg.mono Finset.subset_union_right)
  have hg := h.keep (ag.mono (all (by decide)))
  have qn : e 108=x.num := zq.num
  have qd : e 109=(x.den:ℤ) := zq.den
  have keep : Rational.Pair g 188 x := by constructor <;>
    simp [g,os,Relax.q,metric,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,qn,qd,le.1]
  have optr := (eg 190 (by decide)).trans ((ce _ (by decide)).trans ((bc _ (by decide)).trans bp))
  obtain ⟨u,ko,oldScore,_,gu,oq⟩ := originIn B old p s (k+1) T X L Relax.old (by decide)
    {room with vector := Or.inr endAt} addrW limB (by (dsimp [L]; omega)) (by omega) win ⟨top,width⟩ g
    ⟨hg.matrix,vo.bank ag (by decide),optr,hg.literals⟩
  have qx := keepPair gu (by decide) (by decide) keep
  have args : ∀ rz ∈ cs, u rz.1=rz.2 := by
    simp only [cs,compareArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨qx.num, qx.den, oq.num, oq.den⟩
  have check : (UniformVEnum.Scalar.check Relax.compareOld (registerKeys cs)).isSome=true := by
    change (UniformVEnum.Scalar.check Relax.compareOld {188,189,108,109}).isSome=true; decide
  obtain ⟨out,l,cmp⟩ := scalar_run Relax.compareOld _ u _ check (agreeImage cs args) win cap
    ((by omega : (scalarTrace Relax.compareOld (registerImage cs)).2.width≤X).trans width)
  exact ⟨_,_,first.seq (meter.seq (newScore.seq (move.seq (oldScore.seq (cmp.seq (Steps.skip _ _))))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
