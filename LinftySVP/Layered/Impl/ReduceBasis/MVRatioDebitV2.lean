import LinftySVP.Layered.Impl.ReduceBasis.MVRatioPath
import LinftySVP.Layered.Impl.ReduceBasis.MVPickDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26
set_option maxRecDepth 9000

def ratioTermWidth (d w : ℕ) := w+2*rowWidth d w
def ratioSumWidth (m d w : ℕ) := 1+m*(ratioTermWidth d w+1)
def ratioOperandLimit (m d w : ℕ) := w+ratioTermWidth d w+2*ratioSumWidth m d w+1
def ratioTime (m d w : ℕ) :=
  let k := 74+60*ratioOperandLimit m d w
  9+(5+rowTime d w+6+4*k)*m+2*k

private def ratioRow (tr zr : R) := seqs [positionRow 100 zr,getQ 102 tr 100,qbin .mul 104 102 rowValue,
  qbin .add metric metric 104,qbin .mul 106 rowValue rowValue,qbin .add 110 110 106]

private theorem ratio_row {m d p s tp zp} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R)
    (a : Memory) (src : MetricInput B t z tr zr p s tp zp a) (th : 112≤tr.val) (zh : 112≤zr.val)
    (i : Fin m) (ix : a 100=(i.val : ℤ))
    (w : ℕ) (wb : width B≤w) (wt : pwidth t≤w) (wz : zwidth z≤w)
    (acc : Rational.Pair a 108 (qsum (fun j => t j*position B z j) i.val))
    (len : Rational.Pair a 110 (qsum (fun j => (position B z j)^2) i.val)) :
    let D := ((locals 112).erase 100).erase 101
    let K := ratioOperandLimit m d w
    ∃ u, Physical (ratioRow tr zr) a u ∧ SameOutside D a u ∧
      Rational.Pair u 108 (qsum (fun j => t j*position B z j) (i.val+1)) ∧
      Rational.Pair u 110 (qsum (fun j => (position B z j)^2) (i.val+1)) ∧
      Executed.count (ratioRow tr zr) a ≤ rowTime d w+6+4*(74+60*K) := by
  intro D K
  let f (j : Fin m) := t j*position B z j
  let g (j : Fin m) := (position B z j)^2
  let T := ratioTermWidth d w
  let S := ratioSumWidth m d w
  have tiny : w≤K := by dsimp [K,ratioOperandLimit]; omega
  have row : rowWidth d w≤T := by dsimp [T,ratioTermWidth]; omega
  have term : T≤K := by dsimp [K,T,ratioOperandLimit]; omega
  have prefixW : S≤K := by dsimp only [S,K,ratioOperandLimit]; omega
  have wf (j : Fin m) : Rational.Width (f j) T :=
    width_mono (width_times (point_word t j wt) (position_width B z j wb wz)) (by dsimp [T,ratioTermWidth]; omega)
  have wg (j : Fin m) : Rational.Width (g j) T := by
    dsimp [g]; rw [pow_two]
    exact width_mono (width_times (position_width B z j wb wz) (position_width B z j wb wz)) (by dsimp [T,ratioTermWidth]; omega)
  have pfx (h : Fin m → ℚ) (ww : ∀ j, Rational.Width (h j) T) : Rational.Width (qsum h i.val) K :=
    width_mono (width_sum h ww i.val i.isLt.le) ((Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) 1).trans prefixW)
  obtain ⟨b,c,first,read,ab,bc,bz,pt⟩ := metric_inputs src (by omega) (by omega) i ix
  have ac : SameOutside D a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have prior := keepPair bc (by decide) (by decide) (keepPair ab (by decide) (by decide) acc)
  have old := keepPair bc (by decide) (by decide) (keepPair ab (by decide) (by decide) len)
  have lit {u : Memory} (fr : SameOutside D a u) := local_literals (fr.mono (by decide : D⊆locals 112)) src.literals
  obtain ⟨e,mul,ce,product⟩ := qbin_path .mul 104 102 90 c (t i) (position B z i) (lit ac) pt bz
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ae : SameOutside D a e := ac.trans (ce.mono (by decide))
  have oldE := keepPair ce (by decide) (by decide) prior
  obtain ⟨j,plus,ej,dotVal⟩ := qbin_path .add 108 108 104 e (qsum f i.val) (f i) (lit ae) oldE product
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have aj : SameOutside D a j := ae.trans (ej.mono (by decide))
  have rowJ := keepPair ej (by decide) (by decide) (keepPair ce (by decide) (by decide) bz)
  obtain ⟨k,sq,jk,sqVal⟩ := qbin_path .mul 106 90 90 j (position B z i) _ (lit aj) rowJ rowJ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ak : SameOutside D a k := aj.trans (jk.mono (by decide))
  have sqK : Rational.Pair k 106 (g i) := by simpa [g,Rational.Kind.value,pow_two] using sqVal
  have oldK := keepPair jk (by decide) (by decide) (keepPair ej (by decide) (by decide) (keepPair ce (by decide) (by decide) old))
  obtain ⟨u,add,ku,lenVal⟩ := qbin_path .add 110 110 106 k (qsum g i.val) (g i) (lit ak) oldK sqK
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rw' := width_mono (position_width B z i wb wz) (row.trans term)
  have fc := row_count B z i p s zp 100 zr (by decide) (by omega) a src.matrix src.vector src.vectorPtr ix src.literals w wb wz
  have rc := Executed.straight_bound read (k := 6) (by rfl)
  have c₁ := qbin_count .mul 104 102 90 c _ _ K (width_mono (point_word t i wt) tiny) rw' (lit ac) pt bz
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c₂ := qbin_count .add 108 108 104 e _ _ K (pfx f wf) (width_mono (wf i) term) (lit ae) oldE product
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c₃ := qbin_count .mul 106 90 90 j _ _ K rw' rw' (lit aj) rowJ rowJ
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c₄ := qbin_count .add 110 110 106 k _ _ K (pfx g wg) (width_mono (wg i) term) (lit ak) oldK sqK
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let fin := add.seq (Physical.skip _)
  let rr := sq.seq fin
  let pp := plus.seq rr
  let qq := mul.seq pp
  have dotU := keepPair ku (by decide) (by decide) (keepPair jk (by decide) (by decide) dotVal)
  refine ⟨u,first.seq (read.seq qq),ak.trans (ku.mono (by decide)),qsum_next f i ▸ dotU,qsum_next g i ▸ lenVal,?_⟩
  change Executed.count (.seq (positionRow 100 zr) (.seq (getQ 102 tr 100) (.seq (qbin .mul 104 102 90)
    (.seq (qbin .add 108 108 104) (.seq (qbin .mul 106 90 90) (.seq (qbin .add 110 110 106) .skip)))))) a ≤ _
  rw [Executed.seq first (read.seq qq),Executed.seq read qq,Executed.seq mul pp,Executed.seq plus rr,
    Executed.seq sq fin,Executed.seq add (Physical.skip _),Executed.skip]; omega

theorem ratio_count {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) {p s tp zp v}
    (input : MetricInput B t z tr zr p s tp zp v) (th : 112≤tr.val) (zh : 112≤zr.val)
    (w : ℕ) (wb : width B≤w) (wt : pwidth t≤w) (wz : zwidth z≤w) :
    Executed.count (ratioCode tr zr) v ≤ ratioTime m d w := by
  let D := locals 112
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := t i*position B z i
  let g (i : Fin m) := (position B z i)^2
  let K := ratioOperandLimit m d w
  let S := ratioSumWidth m d w
  let per := rowTime d w+6+4*(74+60*K)
  let body := ratioRow tr zr
  let I (j : ℕ) (u : Memory) := SameOutside D v u ∧ Rational.Pair u 108 (qsum f j) ∧ Rational.Pair u 110 (qsum g j)
  have wd : W⊆D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (j : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : I j a) : I j b :=
    ⟨h.1.trans (fr.mono (by decide)),keepPair fr (by decide) (by decide) h.2.1,keepPair fr (by decide) (by decide) h.2.2⟩
  have visit (j : Fin m) (a : Memory) (h : I j.val a) (ix : a 100=(j.val : ℤ))
      (_ : a 101=((m-j.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ I (j.val+1) b ∧ Executed.count body a≤per := by
    obtain ⟨b,go,fr,dot,l,cost⟩ := ratio_row B t z tr zr a (input.keep (by decide) th zh h.1) th zh j ix w wb wt wz h.2.1 h.2.2
    exact ⟨b,go,fr,⟨h.1.trans (fr.mono wd),dot,l⟩,cost⟩
  let setup := qset metric 0 ++ qset 110 0
  let a := evalBlock setup v
  have start := Physical.blockRun setup v (by simp [setup,qset,Named.Op.lower])
  have fr : SameOutside D v a := evalBlock_frame (by simp [setup,qset,metric,writesIn,Op.writeAddress,Named.Op.lower,bank,D,locals])
  have init : I 0 a := by
    refine ⟨fr,?_,?_⟩ <;> constructor <;> simp [a,setup,qset,metric,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply]
  have ini := input.keep (by decide : 112≤160) th zh fr
  obtain ⟨b,loop,_,h,cost⟩ := Executed.times_const_path (i := 100) (k := 101) (len := rows) (t := body) per
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) stable visit a init
    ini.matrix.height ini.literals.1 ini.literals.2.1
  have fw (i : Fin m) : Rational.Width (f i) (ratioTermWidth d w) :=
    width_mono (width_times (point_word t i wt) (position_width B z i wb wz)) (by dsimp [ratioTermWidth]; omega)
  have gw (i : Fin m) : Rational.Width (g i) (ratioTermWidth d w) := by
    dsimp only [g]; rw [pow_two]
    exact width_mono (width_times (position_width B z i wb wz) (position_width B z i wb wz)) (by dsimp [ratioTermWidth]; omega)
  have dotW := width_sum f fw m le_rfl
  have lenW := width_sum g gw m le_rfl
  have double := width_plus dotW dotW
  have sk : S≤K := by dsimp only [K,S,ratioOperandLimit]; omega
  have dw : S+S+1≤K := by dsimp only [K,S,ratioOperandLimit]; omega
  have lb := local_literals h.1 input.literals
  obtain ⟨c,dbl,bc,out⟩ := qbin_path .add 108 108 108 b _ _ lb h.2.1 h.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have lc := local_literals (h.1.trans (bc.mono (by decide : insert 108 (insert 109 (locals 44))⊆D))) input.literals
  have normC := keepPair bc (by decide) (by decide) h.2.2
  obtain ⟨u,div,_,_⟩ := qbin_path .div 108 108 110 c _ _ lc out normC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v1 := width_mono dotW sk
  have n1 := qbin_count .add 108 108 108 b _ _ K v1 v1 lb h.2.1 h.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n2 := qbin_count .div 108 108 110 c _ _ K (width_mono double dw) (width_mono lenW sk) lc out normC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let fin := div.seq (Physical.skip _)
  change Executed.count (.seq (block setup) (.seq (times 100 101 rows body) (.seq (qbin .add 108 108 108) (.seq (qbin .div 108 108 110) .skip)))) v ≤ _
  rw [Executed.seq start (loop.seq (dbl.seq fin)),Executed.seq loop (dbl.seq fin),Executed.seq dbl fin,
    Executed.seq div (Physical.skip _),Executed.skip,Executed.block setup v (by simp [setup,qset,Named.Op.lower])]
  change 4+(_+(_+(_+0))) ≤ 9+(5+rowTime d w+6+4*(74+60*K))*m+2*(74+60*K)
  have paid : Executed.count (times 100 101 rows body) a≤5+(5+per)*m := cost
  dsimp only [per] at paid; simp only [Nat.add_assoc] at paid ⊢; omega

theorem ratio_quarter (m d w : ℕ) (mr : m≤w) (dr : d≤w) (floor : 3≤w) :
    4*ratioTime m d w ≤ arithmeticFee w := by
  have grow : ratioTime m d w ≤ ratioTime w w w := by
    dsimp only [ratioTime,rowTime,rowOperandLimit,rowWidth,ratioOperandLimit,ratioTermWidth,ratioSumWidth]
    gcongr
  apply (Nat.mul_le_mul_left _ grow).trans
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le floor
  dsimp only [ratioTime,rowTime,rowOperandLimit,ratioOperandLimit,ratioSumWidth,ratioTermWidth,rowWidth,arithmeticFee]
  ring_nf; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
