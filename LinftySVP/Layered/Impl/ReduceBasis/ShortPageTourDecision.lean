import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourBody

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideTour
open private SlideTour.loaded SlideTour.difference from LinftySVP.Layered.Impl.ReduceBasis.SlideTourDecision

private theorem tagStep (w : Window) (b : Bool) (u : Memory) (hi : 256<w.hi) :
    ∃ z n, Steps w (writeTag b) u z n := by
  cases b <;> refine ⟨_,_,Steps.block _ ?_⟩ <;>
    simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands] <;> window_close

private theorem comparedP {m d W} (w : Window) (X Y : Mat m d) (a b q : ℕ) (hq : q<d)
    (hw : 2*W+4 ≤ (w.env 0).width) (ae : a+2*d ≤ w.hi) (be : b+2*d ≤ w.hi)
    (xw : Rational.Width (gsSq X ⟨q,hq⟩) W) (yw : Rational.Width (gsSq Y ⟨q,hq⟩) W) :
    InstallWindow.Safety w compare (Norms X Y a b q) := by
  let x := gsSq X ⟨q,hq⟩
  let y := gsSq Y ⟨q,hq⟩
  have x1 : bits (x.num*(y.den : ℤ)) ≤ W+W := (Random.bits_mul_le ..).trans (Nat.add_le_add xw.num yw.den)
  have y1 : bits (y.num*(x.den : ℤ)) ≤ W+W := (Random.bits_mul_le ..).trans (Nat.add_le_add yw.num xw.den)
  have four : bits (4:ℤ)=3 := by decide
  have x4 : bits (x.num*(y.den : ℤ)*4) ≤ W+W+3 := (Random.bits_mul_le ..).trans (Nat.add_le_add x1 four.le)
  have diff : bits (SlideTour.difference x y) ≤ (w.env 0).width := by
    have ww := Random.bits_sub_le _ _ (y1.trans (Nat.le_add_right _ 3)) x4
    unfold SlideTour.difference
    rw [show 4*x.num*(y.den : ℤ)=x.num*y.den*4 by ring]
    exact ww.trans (by omega)
  have ap : ((a : ℤ)+((q : ℤ)+q)).toNat=a+2*q := by omega
  have bp : ((b : ℤ)+((q : ℤ)+q)).toNat=b+2*q := by omega
  have ad : ((a : ℤ)+((q : ℤ)+q)+1).toNat=a+2*q+1 := by omega
  have bd : ((b : ℤ)+((q : ℤ)+q)+1).toNat=b+2*q+1 := by omega
  have blockRun := InstallWindow.recover (SlideTour.loaded X Y a b q hq) (w := w) (by
    intro u h
    have ha := h.aboveLeft
    have hb := h.aboveRight
    have vals : u (a+2*q)=x.num ∧ u (a+2*q+1)=(x.den : ℤ) ∧
        u (b+2*q)=y.num ∧ u (b+2*q+1)=(y.den : ℤ) :=
      ⟨(h.leftPair ⟨q,hq⟩).num,(h.leftPair ⟨q,hq⟩).den,(h.rightPair ⟨q,hq⟩).num,(h.rightPair ⟨q,hq⟩).den⟩
    have xa (i : ℕ) (hi : i≤146) : a+2*q≠i := by omega
    have xd (i : ℕ) (hi : i≤146) : a+2*q+1≠i := by omega
    have ya (i : ℕ) (hi : i≤146) : b+2*q≠i := by omega
    have yd (i : ℕ) (hi : i≤146) : b+2*q+1≠i := by omega
    have wx := xw.num
    have dx := xw.den
    have wy := yw.num
    have dy := yw.den
    change bits x.num ≤ W at wx
    change bits (x.den : ℤ) ≤ W at dx
    change bits y.num ≤ W at wy
    change bits (y.den : ℤ) ≤ W at dy
    refine ⟨_,_,Steps.block _ ?_⟩
    simp (disch := decide) [compareOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,h.index,h.left,h.right,ap,bp,ad,bd,xa,xd,ya,yd,vals]
    (repeat' apply And.intro) <;> first
      | exact dx.trans (by omega) | exact dy.trans (by omega)
      | omega | exact Top.abBelow (by omega) | exact Top.bitsBelow (by omega)
      | (push_cast; window_close)
      | (repeat' rw [←Nat.cast_add]; exact Top.bitsBelow (by omega)))
  intro u hu
  have hi : 256<w.hi := by have := hu.aboveLeft; omega
  obtain ⟨z,i,run,tag⟩ := blockRun u hu
  have small : bits (z (146:R).val) ≤ (w.env 0).width := by change bits (z 146) ≤ _; rw [tag]; exact diff
  by_cases on : 0<z (146:R).val
  · obtain ⟨v,j,st⟩ := tagStep w true z hi
    exact ⟨_,i+(1+j),run.seq (Steps.ifTrue on hi small st)⟩
  · obtain ⟨v,j,st⟩ := tagStep w false z hi
    exact ⟨_,i+(1+j+2),run.seq (Steps.ifFalse on hi small st)⟩

theorem decisionP {m d W} (w : Window) (X Y : Mat m d) (l : Tables m d) (q : ℕ) (hq : q<d)
    (room : l.work<w.hi) (dh : d<w.hi) (hw : 2*W+4 ≤ (w.env 0).width)
    (xw : Rational.Width (gsSq X ⟨q,hq⟩) W) (yw : Rational.Width (gsSq Y ⟨q,hq⟩) W) :
    Top.PRule w decision scratch
      [reg 170 l.left,reg 171 l.right,reg 172 q,reg 161 d,basis l.left (SlideGram.squareRow X),
        basis l.right (SlideGram.squareRow Y)] [reg 9 (flag X Y q).toNat] 21 := by
  apply recoverPaid (normRead X Y l q)
  intro u hu
  obtain ⟨left,right,idx,rank,x,y,_⟩ := hu
  have norms : Norms X Y l.left l.right q u := by
    refine ⟨(scalar_holds ..).mp left,(scalar_holds ..).mp right,(scalar_holds ..).mp idx,(scalar_holds ..).mp rank,
      ?_,?_,by tour_layout l,by tour_layout l⟩
    · intro j; simpa [SlideGram.squareRow] using (SlideWire.toPairs _ l.left u x 0 j)
    · intro j; simpa [SlideGram.squareRow] using (SlideWire.toPairs _ l.right u y 0 j)
  let z := evalBlock [.sub 146 161 172] u
  have high : 256<w.hi := by tour_layout l
  have first : Steps w (Layered.block [.sub 146 161 172]) u z 1 := by
    apply Steps.block
    simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,norms.rank,norms.index]; window_close
  have fr : SameOutside scratch u z := by apply evalBlock_frame; simp [writesIn,scratch,Named.Op.lower,bank,Op.writeAddress]
  have test : z 146=(d : ℤ)-q := by simp [z,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,norms.rank,norms.index]
  have bw : bits (z (146:R).val) ≤ (w.env 0).width := by
    change bits (z 146) ≤ _; rw [test]; exact Top.fillNatDiffBits (Top.abBelow dh) (Top.abBelow (hq.trans dh))
  obtain ⟨last,n,cmp⟩ := comparedP w X Y l.left l.right q hq hw (by tour_layout l) (by tour_layout l) xw yw z (norms.keep fr)
  exact ⟨_,1+(1+n),first.seq (Steps.ifTrue (by change 0<z 146; rw [test]; omega) high bw cmp)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
