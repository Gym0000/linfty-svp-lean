import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRational
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVectorBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVPositionCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedScore (RowIn)
set_option linter.unusedSimpArgs false

/-- The strided matrix source and one coefficient array at a chosen top. -/
structure ScoreRoom (m d p pitch zp T : ℕ) : Prop where
  bank : 257 ≤ T
  rows : m ≤ T
  columns : d ≤ T
  stride : pitch ≤ T
  cells : ∀ (i : Fin m) (j : Fin d), p+i.val*pitch+2*j.val+2 ≤ T
  vector : zp=0 ∨ zp+d ≤ T

theorem zeroPairSteps (dst : R) {w : Window} (m : Memory) (cap : 257≤w.hi) (wide : 1≤(w.env 0).width) :
    Steps w (block (qset dst 0)) m (evalBlock (qset dst 0) m) 2 := by
  apply Steps.block
  have n := (dst+1).isLt.trans cap
  simp [qset,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,(dst.isLt.trans cap),n,
    show bits (0:ℤ) ≤ _ from Nat.zero_le (w.env 0).width,show bits (1:ℤ) ≤ _ from wide]

theorem positionRowIn {m d} (B : Mat m d) (z : Coeff d) (i : Fin m) (p pitch zp T X L : ℕ)
    (row zz : R) (rh : 100≤row.val) (zh : 100≤zz.val) (layout : ScoreRoom m d p pitch zp T)
    (addrW : T.size≤X) (wb : width B≤L) (wz : zwidth z≤L) (numW : 2*rowOperandLimit d L+1≤X) :
    FragmentIn (positionRow row zz) (locals 100) (RowIn B z i p pitch zp row zz)
      (fun b => Rational.Pair b 90 (position B z i)) ⟨rowTime d L,T,X⟩ := by
  apply runWithSpec (fun v h => positionRow_path B z i p pitch zp row zz rh zh v h.basisAt h.coeff h.ptr h.idx h.lit)
  intro w fit v h
  let K := rowOperandLimit d L
  let D := locals 100
  let W := (D.erase 92).erase 93
  let f (j : Fin d) := B i j*(z j:ℚ)
  let Inv (k : ℕ) (a : Memory) := SameOutside D v a ∧ Rational.Pair a 90 (qsum f k)
  let body := seqs [basisCell 94 row 92,getZ 96 zz 92,op (.const 97 1),qbin .mul 98 94 96,qbin .add 90 90 98]
  have sub : W⊆D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (j : ℕ) {a b : Memory} (g : SameOutside (cursors 92 93) a b) (inv : Inv j a) : Inv j b :=
    ⟨inv.1.trans (g.mono (by decide)),keepPair g (by decide) (by decide) inv.2⟩
  have Lk : L≤K := by dsimp [K,rowOperandLimit]; omega
  have kx : 2*K+1≤X := numW
  have oneX : 1≤X := by omega
  have loop := FragmentIn.times 92 93 rank body d (160+120*K) T X Inv W (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) stable layout.bank (max_le oneX ((Nat.size_le_size layout.columns).trans addrW)) (by
      intro j win cap a pre
      obtain ⟨inv,idx,_,_⟩ := pre
      have ctx := h.keep rh zh inv.1
      have bW := SlideArrayCost.widthAt B i j wb
      have zW := coeff_word z j wz
      have qFit : (⟨74+60*K,257,2*K+1⟩ : Budget).fits win := ⟨layout.bank.trans cap.1,kx.trans cap.2⟩
      obtain ⟨b,k,loadB,kf,ab,qb⟩ := basisCellIn 94 row 92 p pitch i.val j.val T X (B i j) (by decide) (by decide) (by decide)
        ctx.basisAt.above (layout.cells i j) addrW ((Nat.size_le_size (i.isLt.le.trans layout.rows)).trans addrW)
        ((Nat.size_le_size layout.stride).trans addrW) (MV.width_mono bW (by omega)) win cap a
        ⟨ctx.basisAt.first,ctx.basisAt.pitch,ctx.idx,idx,ctx.lit.2.1,ctx.basisAt.cell i j⟩
      have fb := ab.mono (by decide : pairWrites 94 ⊆ W)
      have bh := h.keep rh zh (inv.1.trans (fb.mono sub))
      have heap : zp=0 ∨ 257<zp ∧ zp+j.val<T := by
        rcases bh.coeff with h|⟨high,_⟩
        · exact Or.inl h.1
        · exact Or.inr ⟨high,by rcases layout.vector with z|e <;> have := j.isLt <;> omega⟩
      have val : (if zp=0 then 0 else b (zp+j.val))=z j := by
        rcases bh.coeff with ⟨e,zero⟩|⟨high,read⟩
        · simp [e,zero]
        · simp [show zp≠0 by omega,read j]
      obtain ⟨c,l,loadZ,lf,bc,cz⟩ := getZIn 96 zz 92 zp j.val T X (z j) layout.bank heap addrW
        ((SlideMemory.digit_le_width z j).trans (wz.trans (by omega))) win cap b
        ⟨bh.ptr,(ab _ (by decide)).trans idx,val⟩
      change c 96=z j at cz
      let e := c.update 97 1
      have one : Steps win (op (.const 97 1)) c e 1 :=
        constStep 97 1 (layout.bank.trans cap.1) (oneX.trans cap.2)
      have ce := (SameOutside.refl ({97}:Finset ℕ) c).update (by decide : 97∈({97}:Finset ℕ)) 1
      have ac := fb.trans (bc.mono (by decide : insert 96 (locals 50) ⊆ W))
      have ae := ac.trans (ce.mono (by decide : ({97}:Finset ℕ)⊆W))
      have le := local_literals (inv.1.trans (ae.mono sub)) h.lit
      have mat := keepPair ce (by decide) (by decide) (keepPair bc (by decide) (by decide) qb)
      have co : Rational.Pair e 96 (z j : ℚ) := by constructor <;> simp [e,Finsupp.update_apply,cz]
      obtain ⟨g,hg,mul,mf,eg,prod⟩ := qbinIn .mul 98 94 96 (B i j) (z j) K (MV.width_mono bW Lk) (MV.width_mono zW Lk)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) win qFit e ⟨le,mat,co⟩
      have ag := ae.trans (eg.mono (by decide : insert 98 (insert 99 (locals 44))⊆W))
      have prev := keepPair eg (by decide) (by decide) (keepPair ce (by decide) (by decide)
        (keepPair bc (by decide) (by decide) (keepPair ab (by decide) (by decide) inv.2)))
      have wl : Rational.Width (qsum f j.val) K := MV.width_mono (row_prefix_width B z i j.val j.isLt.le wb wz) (Nat.le_add_right ..)
      have wr := MV.width_mono (width_times bW zW) (by dsimp [K,rowOperandLimit]; omega : L+L≤K)
      obtain ⟨v',hv,add,af,gv,out⟩ := qbinIn .add 90 90 98 (qsum f j.val) (f j) K wl wr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) win qFit g
        ⟨local_literals (inv.1.trans (ag.mono sub)) h.lit,prev,prod⟩
      have frame := ag.trans (gv.mono (by decide : insert 90 (insert 91 (locals 44)) ⊆ W))
      refine ⟨_,_,loadB.seq (loadZ.seq (one.seq (mul.seq (add.seq (Steps.skip _ _))))),?_,frame,
        ⟨inv.1.trans (frame.mono sub),qsum_next f j ▸ out⟩⟩
      change k≤7 at kf
      change l≤4 at lf
      change hg≤74+60*K at mf
      change hv≤74+60*K at af
      change k+(l+(1+(hg+(hv+0)))) ≤ 160+120*K
      omega)
  have start := zeroPairSteps 90 v (layout.bank.trans fit.1) (oneX.trans fit.2)
  obtain ⟨_,keep,zq⟩ := zeroPair 90 v (by decide)
  have fr := keep.mono (by decide : ({90,91}:Finset ℕ)⊆D)
  have lit := local_literals fr h.lit
  obtain ⟨b,j,run,fee,_⟩ := loop w fit _ ⟨⟨fr,by simpa using zq⟩,(fr _ (by decide)).trans h.basisAt.columns,lit.1,lit.2.1⟩
  refine ⟨_,_,start.seq (run.seq (Steps.skip _ _)),?_⟩
  change j≤5+(5+(160+120*K))*d at fee
  rw [show 5+(160+120*K)=165+120*K by omega] at fee
  change 2+(j+0)≤7+(165+120*K)*d
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
