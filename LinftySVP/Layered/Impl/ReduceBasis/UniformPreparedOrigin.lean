import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPosition
import LinftySVP.Layered.Impl.ReduceBasis.MVScoreCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedScore (ScoreIn)

def originWords (m d W : ℕ) := max (2*rowOperandLimit d W+1) (2*scoreOperandLimit m d W+1)

theorem originIn {m d} (B : Mat m d) (z : Coeff d) (p s zp T X L : ℕ) (zr : R)
    (zh : 110≤zr.val) (layout : ScoreRoom m d p s zp T) (addrW : T.size≤X) (wb : width B≤L)
    (wz : zwidth z≤L) (numW : originWords m d L≤X) :
    FragmentIn (scoreCode zero zr) (locals 110) (ScoreIn B z p s zp zr)
      (fun u => Rational.Pair u 108 (C5.score B 0 z)) ⟨scoreTime m d L,T,X⟩ := by
  apply runWithSpec (fun u h => origin_score_path B z zr h.basisAt h.coeff h.ptr h.lit zh)
  intro w fit v h
  let K := scoreOperandLimit m d L
  let D := locals 110
  let W := (D.erase 100).erase 101
  let term (i : Fin m) := (position B z i)^2
  let Inv (i : ℕ) (a : Memory) := SameOutside D v a ∧ Rational.Pair a 108 (qsum term i)
  let body := seqs [positionRow 100 zr,getQ 102 zero 100,qbin .add 104 102 rowValue,
    qbin .mul 106 104 104,qbin .add metric metric 106]
  have sub : W⊆D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (i : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : Inv i a) : Inv i b :=
    ⟨h.1.trans (fr.mono (by decide)),keepPair fr (by decide) (by decide) h.2⟩
  have scoreK : 2*K+1 ≤ X := (le_max_right ..).trans numW
  have roomK : 1 ≤ K ∧ rowWidth d L≤K ∧ 2*rowWidth d L≤K := by
    dsimp only [K,scoreOperandLimit,residualWidth,scoreWidth]; omega
  have wk0 : Rational.Width 0 K := MV.width_mono (by constructor <;> decide : Rational.Width 0 1) roomK.1
  have widthPos (i : Fin m) := position_width B z i wb wz
  have termW (i : Fin m) : Rational.Width (term i) (2*rowWidth d L) := by
    simpa only [term,pow_two,two_mul] using width_times (widthPos i) (widthPos i)
  have prefixW (i : Fin m) : Rational.Width (qsum term i.val) K := by
    apply MV.width_mono (width_sum _ termW _ i.isLt.le)
    have cap := Nat.mul_le_mul i.isLt.le (by unfold residualWidth; omega : 2*rowWidth d L+1 ≤ 2*residualWidth d L+1)
    dsimp only [K,scoreOperandLimit,scoreWidth]; omega
  have oneX : 1≤X := by omega
  have loop := FragmentIn.times 100 101 rows body m (rowTime d L+6+3*(74+60*K)) T X Inv W (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) stable layout.bank
    (max_le oneX ((Nat.size_le_size layout.rows).trans addrW)) (by
      intro i win cap a pre
      obtain ⟨inv,ix,_,_⟩ := pre
      have ctx := h.keep zh inv.1
      have addr := layout.bank.trans cap.1
      have zW : bits (0:ℤ)≤(win.env 0).width := Nat.zero_le _
      have qFit : (⟨74+60*K,257,2*K+1⟩:Budget).fits win := ⟨addr,scoreK.trans cap.2⟩
      obtain ⟨b,k,row,rf,ab,prod⟩ := positionRowIn B z i p s zp T X L 100 zr (by decide) (by omega)
        layout addrW wb wz ((le_max_left ..).trans numW) win cap a ⟨ctx.basisAt,ctx.coeff,ctx.ptr,ix,ctx.lit⟩
      have lb := local_literals ab ctx.lit
      have load : ∃ c, Steps win (getQ 102 zero 100) b c 5 :=
        ⟨_,Steps.ifFalse (lb.1 ▸ (by decide : ¬0<(0:ℤ))) addr (lb.1 ▸ zW) (zeroPairSteps 102 b addr (oneX.trans cap.2))⟩
      obtain ⟨c,null⟩ := load
      obtain ⟨c',ref,bc,zeroQ⟩ := getQ_path 102 zero 100 b 0 i.val 0 (by decide) (by decide) (by decide) lb.1
        ((ab _ (by decide)).trans ix) lb.2.1 (Or.inl ⟨rfl,rfl⟩)
      obtain rfl : c=c' := ref.memory null
      have ac : SameOutside W a c := (ab.mono (by decide)).trans (bc.mono (by decide))
      have light {u : Memory} (f : SameOutside W a u) := local_literals (inv.1.trans (f.mono sub)) h.lit
      have word := MV.width_mono (widthPos i) roomK.2.1
      obtain ⟨e,l,add,af,ce,res⟩ := qbinIn .add 104 102 90 0 (position B z i) K wk0 word
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) win qFit c
        ⟨light ac,zeroQ,keepPair bc (by decide) (by decide) prod⟩
      have ae := ac.trans (ce.mono (by decide))
      have val : Rational.Pair e 104 (position B z i) := by simpa [Rational.Kind.value] using res
      obtain ⟨g,j,square,sf,eg,sq⟩ := qbinIn .mul 106 104 104 (position B z i) _ K word word
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) win qFit e ⟨light ae,val,val⟩
      have ag := ae.trans (eg.mono (by decide))
      have cache := keepPair eg (by decide) (by decide) (keepPair ce (by decide) (by decide)
        (keepPair bc (by decide) (by decide) (keepPair ab (by decide) (by decide) inv.2)))
      obtain ⟨out,kg,plus,pf,gu,value⟩ := qbinIn .add metric metric 106 (qsum term i.val) (term i) K (prefixW i)
        (MV.width_mono (termW i) roomK.2.2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        win qFit g ⟨light ag,cache,by simpa only [term,pow_two,Rational.Kind.value] using sq⟩
      have fr := ag.trans (gu.mono (by decide))
      refine ⟨_,_,row.seq (null.seq (add.seq (square.seq (plus.seq (Steps.skip _ _))))),?_,fr,
        inv.1.trans (fr.mono sub),qsum_next term i ▸ value⟩
      change k≤rowTime d L at rf
      change l≤74+60*K at af
      change j≤74+60*K at sf
      change kg≤74+60*K at pf
      change k+(5+(l+(j+(kg+0))))≤rowTime d L+6+3*(74+60*K)
      omega)
  have start := zeroPairSteps metric v (layout.bank.trans fit.1) (oneX.trans fit.2)
  obtain ⟨_,keep,q⟩ := zeroPair metric v (by decide)
  have fr := keep.mono (by decide : ({108,109}:Finset ℕ)⊆D)
  have lit := local_literals fr h.lit
  obtain ⟨b,j,path,fee,_⟩ := loop w fit _
    ⟨⟨fr,by simpa [metric] using q⟩,(fr _ (by decide)).trans h.basisAt.height,lit.1,lit.2.1⟩
  refine ⟨_,_,start.seq (path.seq (Steps.skip _ _)),?_⟩
  change j≤5+(5+(rowTime d L+6+3*(74+60*K)))*m at fee
  change 2+(j+0)≤7+(5+rowTime d L+6+3*(74+60*K))*m
  rw [show 5+(rowTime d L+6+3*(74+60*K))=5+rowTime d L+6+3*(74+60*K) by omega] at fee
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
