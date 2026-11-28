import LinftySVP.Layered.Impl.ReduceBasis.MVMetricWidthsV2
import LinftySVP.Layered.Impl.ReduceBasis.MVRationalBudgetV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

def rowOperandLimit (d W : ℕ) := rowWidth d W+2*W
def rowTime (d W : ℕ) := 7+(165+120*rowOperandLimit d W)*d

theorem row_count {m d} (B : Mat m d) (z : Coeff d) (i : Fin m) (p pitch zp : ℕ)
    (row zz : R) (rh : 100≤row.val) (zh : 100≤zz.val) (v : Memory)
    (br : BasisAt B p pitch v) (zr : CoeffAt v zp z) (ptr : v zz.val=(zp : ℤ))
    (idx : v row.val=(i.val : ℤ)) (lit : Literals v) (limit : ℕ) (wb : width B≤limit) (wz : zwidth z≤limit) :
    Executed.count (positionRow row zz) v ≤ rowTime d limit := by
  let K := rowOperandLimit d limit
  let body := seqs [basisCell 94 row 92,getZ 96 zz 92,op (.const 97 1),
    qbin .mul 98 94 96,qbin .add rowValue rowValue 98]
  let D := locals 100
  let W := (D.erase 92).erase 93
  let f (j : Fin d) := B i j*(z j : ℚ)
  let Inv (k : ℕ) (u : Memory) := SameOutside D v u ∧ Rational.Pair u 90 (qsum f k)
  have sub : W⊆D := by dsimp [W]; exact (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (k : ℕ) {a b : Memory} (g : SameOutside (cursors 92 93) a b) (inv : Inv k a) : Inv k b :=
    ⟨inv.1.trans (g.mono (by decide)),keepPair g (by decide) (by decide) inv.2⟩
  have step (j : Fin d) (a : Memory) (inv : Inv j.val a) (jv : a 92=(j.val : ℤ))
      (_ : a 93=((d-j.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ Inv (j.val+1) b ∧ Executed.count body a ≤ 160+120*K := by
    have src := br.keep (by decide : 100≤160) inv.1
    have ix := (inv.1 _ (outside_reg row rh)).trans idx
    have la := local_literals inv.1 lit
    obtain ⟨b,loadB,fb,bq⟩ := basisCell_path 94 row 92 a _ _ _ _ (B i j) (by decide) (by decide)
      (by decide) br.above src.first src.pitch ix jv la.2.1 (src.cell i j)
    have ab := fb.mono (show pairWrites 94⊆W by decide)
    have vb := inv.1.trans (ab.mono sub)
    have zp' := (vb _ (outside_reg zz zh)).trans ptr
    have jy := (fb 92 (by decide)).trans jv
    obtain ⟨c,loadZ,fc,cz⟩ := getZ_path 96 zz 92 b zp j.val (zr.imp And.left And.left) zp' jy
    have zword : c 96=z j := by
      change c 96=_ at cz
      rw [cz]
      rcases zr.keep (by decide : 100≤257) vb with ⟨rfl,rfl⟩|⟨hi,re⟩
      · simp
      · simpa [show zp≠0 by omega] using re j
    let e := c.update 97 1
    have den : Physical (op (.const 97 1)) c e := Physical.instruction _ _ (by simp [Named.Op.lower])
    have ce := (SameOutside.refl W c).update (by decide : 97∈W) 1
    have ae := (ab.trans (fc.mono (show insert 96 (locals 50)⊆W by decide))).trans ce
    have le := local_literals (inv.1.trans (ae.mono sub)) lit
    have bz := keepPair fc (by decide) (by decide) bq
    have bq' : Rational.Pair e 94 (B i j) := by
      exact keepPair ((SameOutside.refl ({97} : Finset ℕ) c).update (by decide : 97∈({97} : Finset ℕ)) 1) (by decide) (by decide) bz
    have cq : Rational.Pair e 96 (z j : ℚ) := by
      constructor <;> simp [e,Finsupp.update_apply,zword]
    obtain ⟨g,mul,fg,gq⟩ := qbin_path .mul 98 94 96 e (B i j) (z j) le bq' cq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have ag := ae.trans (fg.mono (show insert 98 (insert 99 (locals 44))⊆W by decide))
    have va₂ := keepPair fc (by decide) (by decide) (keepPair fb (by decide) (by decide) inv.2)
    have va := keepPair ((SameOutside.refl ({97} : Finset ℕ) c).update (by decide : 97∈({97} : Finset ℕ)) 1) (by decide) (by decide) va₂
    have vg := keepPair fg (by decide) (by decide) va
    obtain ⟨h,add,fh,hq⟩ := qbin_path .add 90 90 98 g (qsum f j.val) (f j)
      (local_literals (inv.1.trans (ag.mono sub)) lit) vg gq (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have far := ag.trans (fh.mono (show insert 90 (insert 91 (locals 44))⊆W by decide))
    have wbWord := SlideArrayCost.widthAt B i j wb
    have wzWord := coeff_word z j wz
    have bk : limit≤K := by dsimp [K,rowOperandLimit]; omega
    have mulCost := qbin_count .mul 98 94 96 e _ _ K (width_mono wbWord bk) (width_mono wzWord bk) le bq' cq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have part := row_prefix_width B z i j.val j.isLt.le wb wz
    have term := width_times wbWord wzWord
    have addCost := qbin_count .add 90 90 98 g _ _ K (width_mono part (by dsimp [K,rowOperandLimit]; omega))
      (width_mono term (by dsimp [K,rowOperandLimit]; omega)) (local_literals (inv.1.trans (ag.mono sub)) lit) vg gq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have readB := Executed.straight_bound loadB (k := 7) (by rfl)
    have readZ := Executed.straight_bound loadZ (k := 4) (by rfl)
    have last := add.seq (Physical.skip _)
    have both := mul.seq last
    have tail := den.seq both
    have bound : Executed.count body a ≤ 160+120*K := by
      change Executed.count (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ .skip))))) a ≤ _
      unfold rowValue
      rw [Executed.seq loadB (loadZ.seq tail),Executed.seq loadZ tail,Executed.seq den both,
        Executed.seq mul last,Executed.seq add (Physical.skip _),Executed.skip,Executed.atom _ c (by simp [Named.Op.lower])]
      omega
    exact ⟨h,loadB.seq (loadZ.seq (den.seq (mul.seq (add.seq (Physical.skip _))))),far,
      ⟨inv.1.trans (far.mono sub),qsum_next f j ▸ hq⟩,bound⟩
  obtain ⟨zeroRun,keep,zq⟩ := zeroPair 90 v (by decide)
  have fr := keep.mono (show ({90,91} : Finset ℕ)⊆D by decide)
  have la := local_literals fr lit
  obtain ⟨u,run,_,_,actual⟩ := Executed.times_const_path (i := 92) (k := 93) (len := rank) (t := body) (160+120*K)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step _ ⟨fr,by simpa [Inv] using zq⟩ ((fr _ (by decide)).trans br.columns) la.1 la.2.1
  change Executed.count (.seq (block (qset 90 0)) (.seq (times 92 93 rank body) .skip)) v ≤ _
  rw [Executed.seq zeroRun (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,
    Executed.block _ v (by simp [qset,Named.Op.lower])]
  change 2+(Executed.count (times 92 93 rank body) _+0) ≤ _
  calc
    _ ≤ 2+(5+(5+(160+120*K))*d+0) := by omega
    _ = _ := by dsimp [rowTime,K]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
