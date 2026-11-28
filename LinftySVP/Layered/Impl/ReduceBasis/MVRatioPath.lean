import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26

def faceRatio {m d} (B : Mat m d) (t : Point m) (z : Coeff d) :=
  2*(t ⬝ᵥ position B z)/normSq (position B z)

theorem ratio_path {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) {p s tp zp v}
    (input : MetricInput B t z tr zr p s tp zp v) (th : 112≤tr.val) (zh : 112≤zr.val) :
    ∃ u, Physical (ratioCode tr zr) v u ∧ SameOutside (locals 112) v u ∧ Rational.Pair u 108 (faceRatio B t z) := by
  let D := locals 112
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := t i*position B z i
  let g (i : Fin m) := (position B z i)^2
  let Inv (j : ℕ) (u : Memory) := SameOutside D v u ∧ Rational.Pair u 108 (qsum f j) ∧ Rational.Pair u 110 (qsum g j)
  have wd : W⊆D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have cd : cursors 100 101⊆D := by decide
  have stable (j : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : Inv j a) : Inv j b :=
    ⟨h.1.trans (fr.mono cd),keepPair fr (by decide) (by decide) h.2.1,keepPair fr (by decide) (by decide) h.2.2⟩
  have step (i : Fin m) (a : Memory) (h : Inv i.val a) (ix : a 100=(i.val : ℤ))
      (_ : a 101=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical (seqs [positionRow 100 zr,getQ 102 tr 100,qbin .mul 104 102 rowValue,
        qbin .add metric metric 104,qbin .mul 106 rowValue rowValue,qbin .add 110 110 106])
        a b ∧ SameOutside W a b ∧ Inv (i.val+1) b := by
    have src := input.keep (by decide : 112≤160) th zh h.1
    obtain ⟨b,c,first,read,ab,bc,bz,pt⟩ := metric_inputs src (by omega) (by omega) i ix
    have ac : SameOutside W a c := (ab.mono (by decide)).trans (bc.mono (by decide))
    have prior := keepPair bc (by decide) (by decide) (keepPair ab (by decide) (by decide) h.2.1)
    have old := keepPair bc (by decide) (by decide) (keepPair ab (by decide) (by decide) h.2.2)
    have lit {x : Memory} (fr : SameOutside W a x) := local_literals (h.1.trans (fr.mono wd)) input.literals
    obtain ⟨e,mul,ce,term⟩ := qbinAt .mul 104 102 90 (lit ac) pt bz
    have ae : SameOutside W a e := ac.trans (ce.mono (by decide))
    obtain ⟨j,plus,ej,dotVal⟩ := qbinAt .add 108 108 104 (lit ae)
      (keepPair ce (by decide) (by decide) prior) term
    have aj : SameOutside W a j := ae.trans (ej.mono (by decide))
    have rowJ := keepPair ej (by decide) (by decide) (keepPair ce (by decide) (by decide) bz)
    obtain ⟨k,sq,jk,sqVal⟩ := qbinAt .mul 106 90 90 (lit aj) rowJ rowJ
    have ak : SameOutside W a k := aj.trans (jk.mono (by decide))
    have sqK : Rational.Pair k 106 (g i) := by simpa [g,Rational.Kind.value,pow_two] using sqVal
    have oldK := keepPair jk (by decide) (by decide) (keepPair ej (by decide) (by decide)
      (keepPair ce (by decide) (by decide) old))
    obtain ⟨l,sum,kl,lenVal⟩ := qbinAt .add 110 110 106 (lit ak) oldK sqK
    have al : SameOutside W a l := ak.trans (kl.mono (by decide))
    have dotL := keepPair kl (by decide) (by decide) (keepPair jk (by decide) (by decide) dotVal)
    exact ⟨l,first.seq (read.seq (mul.seq (plus.seq (sq.seq (sum.seq (Physical.skip _)))))),al,
      h.1.trans (al.mono wd),qsum_next f i ▸ dotL,qsum_next g i ▸ lenVal⟩
  let setup := qset metric 0 ++ qset 110 0
  let a := evalBlock setup v
  obtain ⟨start, fr⟩ := Physical.blockFrame setup v D
  have z₁ : Rational.Pair a 108 0 := by
    constructor <;> simp [a,setup,qset,metric,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply]
  have z₂ : Rational.Pair a 110 0 := by
    constructor <;> simp [a,setup,qset,metric,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply]
  have init : Inv 0 a := ⟨fr,by simpa using z₁,by simpa using z₂⟩
  have ini := input.keep (by decide : 112≤160) th zh fr
  obtain ⟨b,loop,_,h⟩ := times_path 100 101 rows _ m Inv W
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step a init ini.matrix.height ini.literals.1 ini.literals.2.1
  let dot := qsum f m
  let len := qsum g m
  obtain ⟨c,dbl,bc,dblVal⟩ := qbinAt .add 108 108 108 (local_literals h.1 input.literals) h.2.1 h.2.1
  have vc := h.1.trans (bc.mono (show insert 108 (insert 109 (locals 44))⊆D by decide))
  obtain ⟨e,div,ce,result⟩ := qbinAt .div 108 108 110 (local_literals vc input.literals)
    dblVal (keepPair bc (by decide) (by decide) h.2.2)
  refine ⟨e,start.seq (loop.seq (dbl.seq (div.seq (Physical.skip _)))),vc.trans (ce.mono (by decide)),?_⟩
  simpa [dot,len,f,g,faceRatio,normSq,dotProduct,Rational.Kind.value,two_mul] using result

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
