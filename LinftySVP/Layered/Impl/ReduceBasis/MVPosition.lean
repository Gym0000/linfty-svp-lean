import LinftySVP.Layered.Impl.ReduceBasis.MVRationalAccess
import LinftySVP.Layered.Impl.ReduceBasis.MVCoeffWidth

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem keepPair {D a b i x} (f : SameOutside D a b) (n : i∉D) (d : i+1∉D)
    (q : Rational.Pair a i x) : Rational.Pair b i x := ⟨(f _ n).trans q.num,(f _ d).trans q.den⟩

theorem zeroPair (dst : R) (m : Memory) (dn : (dst+1).val=dst.val+1) :
    let v := evalBlock (qset dst 0) m
    Physical (block (qset dst 0)) m v ∧ SameOutside {dst.val,dst.val+1} m v ∧ Rational.Pair v dst.val 0 := by
  refine ⟨Physical.blockRun _ _ (by simp [qset,Named.Op.lower]),evalBlock_frame ?_,?_⟩
  · simp [qset,writesIn,Op.writeAddress,Named.Op.lower,bank,dn]
  · constructor <;> simp [qset,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,dn]

structure BasisAt {m d} (B : Mat m d) (p s : ℕ) (v : Memory) : Prop where
  height : v rows.val=(m : ℤ)
  columns : v rank.val=(d : ℤ)
  first : v basis.val=(p : ℤ)
  pitch : v stride.val=(s : ℤ)
  above : 257<p
  cell : ∀ i j, Rational.Pair v (p+i.val*s+2*j.val) (B i j)

theorem BasisAt.keep {m d B p s a b k} (rep : @BasisAt m d B p s a) (small : k≤160)
    (fr : SameOutside (locals k) a b) : BasisAt B p s b := by
  have f (r : R) (h : 160≤r.val) := fr r.val (outside_reg _ (small.trans h))
  refine ⟨(f rows (by decide)).trans rep.height,(f rank (by decide)).trans rep.columns,
    (f basis (by decide)).trans rep.first,(f stride (by decide)).trans rep.pitch,rep.above,?_⟩
  intro i j
  have hp := rep.above
  exact keepPair fr (outside_data (by omega) (by omega)) (outside_data (by omega) (by omega)) (rep.cell i j)

theorem CoeffAt.keep {d a b p k} {z : Coeff d} (rep : CoeffAt a p z) (small : k≤257)
    (fr : SameOutside (locals k) a b) : CoeffAt b p z := by
  rcases rep with h|⟨high,v⟩
  · exact Or.inl h
  · exact Or.inr ⟨high,fun i => (fr _ (outside_data small (by omega))).trans (v i)⟩

def qsum {n} (f : Fin n → ℚ) (k : ℕ) := ∑ i ∈ LLL.range n k, f i
@[simp] theorem qsum_zero {n} (f : Fin n → ℚ) : qsum f 0=0 := by simp [qsum]
@[simp] theorem qsum_full {n} (f : Fin n → ℚ) : qsum f n=∑ i, f i := by simp [qsum]
theorem qsum_next {n} (f : Fin n → ℚ) (i : Fin n) : qsum f (i.val+1)=qsum f i.val+f i := by
  simp [qsum,LLL.range_succ,show i∉LLL.range n i.val by simp [LLL.range],add_comm]

theorem positionRow_path {m d} (B : Mat m d) (z : Coeff d) (i : Fin m) (p pitch zp : ℕ)
    (row zz : R) (rh : 100≤row.val) (zh : 100≤zz.val) (v : Memory)
    (br : BasisAt B p pitch v) (zr : CoeffAt v zp z) (ptr : v zz.val=(zp : ℤ))
    (idx : v row.val=(i.val : ℤ)) (lit : Literals v) :
    ∃ u, Physical (positionRow row zz) v u ∧ SameOutside (locals 100) v u ∧
      Rational.Pair u 90 (position B z i) := by
  let D := locals 100
  let W := (D.erase 92).erase 93
  let f (j : Fin d) := B i j*(z j : ℚ)
  let Inv (k : ℕ) (u : Memory) := SameOutside D v u ∧ Rational.Pair u 90 (qsum f k)
  have sub : W⊆D := by dsimp [W]; exact (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have ctr : cursors 92 93 ⊆ D := by decide
  have stable (k : ℕ) {a b : Memory} (g : SameOutside (cursors 92 93) a b) (inv : Inv k a) : Inv k b :=
    ⟨inv.1.trans (g.mono ctr),keepPair g (by decide) (by decide) inv.2⟩
  have step (j : Fin d) (a : Memory) (inv : Inv j.val a) (jv : a 92=(j.val : ℤ))
      (_ : a 93=((d-j.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical (seqs [basisCell 94 row 92,getZ 96 zz 92,op (.const 97 1),
        qbin .mul 98 94 96,qbin .add rowValue rowValue 98]) a b ∧ SameOutside W a b ∧ Inv (j.val+1) b := by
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
    have bc := fc.mono (show insert 96 (locals 50)⊆W by decide)
    have zword : c 96=z j := by
      change c 96=_ at cz
      rw [cz]
      rcases zr.keep (by decide : 100≤257) vb with ⟨rfl,rfl⟩|⟨hi,re⟩
      · simp
      · simpa [show zp≠0 by omega] using re j
    let e := c.update 97 1
    have den : Physical (op (.const 97 1)) c e := Physical.instruction _ _ (by simp [Named.Op.lower])
    have ce := (SameOutside.refl W c).update (by decide : 97∈W) 1
    have ae := (ab.trans bc).trans ce
    have le := local_literals (inv.1.trans (ae.mono sub)) lit
    have bz := keepPair fc (by decide) (by decide) bq
    have bq' : Rational.Pair e 94 (B i j) := by
      exact keepPair ((SameOutside.refl ({97} : Finset ℕ) c).update (by decide : 97∈({97} : Finset ℕ)) 1) (by decide) (by decide) bz
    have cq : Rational.Pair e 96 (z j : ℚ) := by
      constructor <;> simp [e,Finsupp.update_apply,zword]
    obtain ⟨g,mul,fg,gq⟩ := qbinAt .mul 98 94 96 le bq' cq
    have eg := fg.mono (show insert 98 (insert 99 (locals 44))⊆W by decide)
    have ag := ae.trans eg
    have va₁ := keepPair fb (by decide) (by decide) inv.2
    have va₂ := keepPair fc (by decide) (by decide) va₁
    have va := keepPair ((SameOutside.refl ({97} : Finset ℕ) c).update (by decide : 97∈({97} : Finset ℕ)) 1) (by decide) (by decide) va₂
    have vg := keepPair fg (by decide) (by decide) va
    obtain ⟨h,add,fh,hq⟩ := qbinAt .add 90 90 98
      (local_literals (inv.1.trans (ag.mono sub)) lit) vg gq
    have far := ag.trans (fh.mono (show insert 90 (insert 91 (locals 44))⊆W by decide))
    exact ⟨h,loadB.seq (loadZ.seq (den.seq (mul.seq (add.seq (Physical.skip _))))),far,
      inv.1.trans (far.mono sub),qsum_next f j ▸ hq⟩
  obtain ⟨zeroRun,keep,zq⟩ := zeroPair 90 v (by decide)
  have fr := keep.mono (show ({90,91} : Finset ℕ)⊆D by decide)
  have la := local_literals fr lit
  have init : Inv 0 _ := ⟨fr,by simpa [Inv] using zq⟩
  obtain ⟨u,run,_,final⟩ := times_path 92 93 rank _ d Inv W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) stable step _ init ((fr _ (by decide)).trans br.columns) la.1 la.2.1
  exact ⟨u,zeroRun.seq (run.seq (Physical.skip _)),final.1,by simpa [qsum_full,f,position,Matrix.mulVec,dotProduct] using final.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
