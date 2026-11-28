import LinftySVP.Layered.Impl.ReduceBasis.MVPositionCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVScorePath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26

def scoreOperandLimit (m d W : ℕ) := scoreWidth m d W + 2*residualWidth d W
def scoreTime (m d W : ℕ) := 7 + (5+rowTime d W+6+3*(74+60*scoreOperandLimit m d W))*m

private theorem keepTarget {m d B t z tr zr p s tp zp a b k}
    (ctx : @MetricInput m d B t z tr zr p s tp zp a) (small : k≤160) (th : k≤tr.val ∨ tr=zero)
    (zh : k≤zr.val) (fr : SameOutside (locals k) a b) : MetricInput B t z tr zr p s tp zp b := by
  rcases th with high|rfl
  · exact ctx.keep small high zh fr
  · exact ⟨ctx.matrix.keep small fr,ctx.point.keep (by omega) fr,ctx.vector.keep (by omega) fr,
      (fr _ (by simp [locals,zero,show ctl=256 from rfl])).trans ctx.pointPtr,
      (fr _ (outside_reg _ zh)).trans ctx.vectorPtr,local_literals fr ctx.literals⟩

private theorem readRow {m d B t z tr zr p s tp zp a}
    (src : @MetricInput m d B t z tr zr p s tp zp a) (th : 110≤tr.val ∨ tr=zero) (zh : 110≤zr.val)
    (i : Fin m) (ix : a 100=(i.val : ℤ)) :
    ∃ u v, Physical (positionRow 100 zr) a u ∧ Physical (getQ 102 tr 100) u v ∧
      SameOutside (locals 100) a u ∧ SameOutside (pairWrites 102) u v ∧
      Rational.Pair v 90 (position B z i) ∧ Rational.Pair v 102 (t i) := by
  obtain ⟨u,start,fr,q⟩ := positionRow_path B z i p s zp 100 zr (by decide) (by omega) a
    src.matrix src.vector src.vectorPtr ix src.literals
  have ctx := keepTarget src (by decide : 100≤160) (th.imp (fun h => by omega) id) (by omega) fr
  have safe : tr.val≠49 := by rcases th with h|rfl <;> first | omega | decide
  obtain ⟨v,path,f,pt⟩ := getQ_path 102 tr 100 u tp i.val (t i) (by decide) (by decide) safe
    ctx.pointPtr ((fr _ (by decide)).trans ix) ctx.literals.2.1 (ctx.point.cell i)
  exact ⟨u,v,start,path,fr,f,keepPair f (by decide) (by decide) q,pt⟩

private theorem fullPrefix {m d L} (B : Mat m d) (t : Point m) (z : Coeff d) (j : ℕ) (inside : j ≤ m)
    (wb : width B≤L) (wz : zwidth z≤L) (pt : ∀ i, Rational.Width (t i) L) :
    Rational.Width (qsum (fun i => (t i+position B z i)^2) j) (scoreWidth m d L) := by
  have sq (i : Fin m) : Rational.Width ((t i+position B z i)^2) (2*residualWidth d L) := by
    have w := width_plus (pt i) (position_width B z i wb wz)
    rw [pow_two,two_mul]
    exact width_times w w
  exact width_mono (width_sum _ sq _ inside) (Nat.add_le_add_left (Nat.mul_le_mul_right _ inside) 1)

theorem score_count {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) {p s tp zp v}
    (input : MetricInput B t z tr zr p s tp zp v) (th : 110≤tr.val ∨ tr=zero) (zh : 110≤zr.val)
    (limit : ℕ) (wb : width B≤limit) (wz : zwidth z≤limit) (wt : ∀ i, Rational.Width (t i) limit) :
    Executed.count (scoreCode tr zr) v ≤ scoreTime m d limit := by
  let K := scoreOperandLimit m d limit
  let per := rowTime d limit+6+3*(74+60*K)
  let body := seqs [positionRow 100 zr,getQ 102 tr 100,qbin .add 104 102 rowValue,
    qbin .mul 106 104 104,qbin .add metric metric 106]
  let D := locals 110
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := (t i+position B z i)^2
  let Inv (j : ℕ) (u : Memory) := SameOutside D v u ∧ Rational.Pair u 108 (qsum f j)
  have wd : W⊆D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (j : ℕ) {a b : Memory} (g : SameOutside (cursors 100 101) a b) (h : Inv j a) : Inv j b :=
    ⟨h.1.trans (g.mono (by decide)),keepPair g (by decide) (by decide) h.2⟩
  have step (i : Fin m) (a : Memory) (h : Inv i.val a) (ix : a 100=(i.val : ℤ))
      (_ : a 101=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ Inv (i.val+1) b ∧ Executed.count body a ≤ per := by
    have src := keepTarget input (by decide : 110≤160) th zh h.1
    obtain ⟨u,y,start,target,fu,fy,prod,pt⟩ := readRow src th zh i ix
    have uy : SameOutside W a y := (fu.mono (by decide)).trans (fy.mono (by decide))
    have accY := keepPair fy (by decide) (by decide) (keepPair fu (by decide) (by decide) h.2)
    have lit := local_literals (h.1.trans (uy.mono wd)) input.literals
    obtain ⟨g,plus,fg,res⟩ := qbin_path .add 104 102 90 y (t i) (position B z i)
      lit pt prod (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have ag : SameOutside W a g := uy.trans (fg.mono (by decide))
    obtain ⟨b,mul,fb,square⟩ := qbin_path .mul 106 104 104 g (t i+position B z i) _
      (local_literals (h.1.trans (ag.mono wd)) input.literals) res res
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have ab : SameOutside W a b := ag.trans (fb.mono (by decide))
    have accB := keepPair fb (by decide) (by decide) (keepPair fg (by decide) (by decide) accY)
    have sq : Rational.Pair b 106 (f i) := by simpa [f,Rational.Kind.value,pow_two] using square
    obtain ⟨c,add,fc,total⟩ := qbin_path .add 108 108 106 b (qsum f i.val) (f i)
      (local_literals (h.1.trans (ab.mono wd)) input.literals) accB sq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have ac : SameOutside W a c := ab.trans (fc.mono (by decide))
    have rowBill := row_count B z i p s zp 100 zr (by decide) (by omega) a src.matrix src.vector
      src.vectorPtr ix src.literals limit wb wz
    have pointBill := Executed.straight_bound target (k := 6) (by rfl)
    have rowW := position_width B z i wb wz
    have residualW := width_plus (wt i) (position_width B z i wb wz)
    have pW : Rational.Width (qsum f i.val) K :=
      width_mono (fullPrefix B t z i.val i.isLt.le wb wz wt) (by dsimp [K,scoreOperandLimit]; omega)
    have rr : rowWidth d limit ≤ K := by dsimp [K,scoreOperandLimit,residualWidth]; omega
    have tt : limit≤K := by dsimp [K,scoreOperandLimit,residualWidth]; omega
    have vv : residualWidth d limit ≤ K := by dsimp [K,scoreOperandLimit]; omega
    have rr2 : residualWidth d limit+residualWidth d limit ≤ K := by dsimp [K,scoreOperandLimit]; omega
    have sqW : Rational.Width (f i) K := by
      dsimp [f]; rw [pow_two]; exact width_mono (width_times residualW residualW) rr2
    have c₁ := qbin_count .add 104 102 90 y _ _ K (width_mono (wt i) tt) (width_mono rowW rr)
      lit pt prod (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c₂ := qbin_count .mul 106 104 104 g _ _ K (width_mono residualW vv) (width_mono residualW vv)
      (local_literals (h.1.trans (ag.mono wd)) input.literals) res res
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c₃ := qbin_count .add 108 108 106 b _ _ K pW sqW
      (local_literals (h.1.trans (ab.mono wd)) input.literals) accB sq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have stop := add.seq (Physical.skip _)
    have mm := mul.seq stop
    have pp := plus.seq mm
    have bound : Executed.count body a ≤ per := by
      change Executed.count (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ .skip))))) a ≤ _
      unfold rowValue metric
      rw [Executed.seq start (target.seq pp),Executed.seq target pp,Executed.seq plus mm,
        Executed.seq mul stop,Executed.seq add (Physical.skip _),Executed.skip]
      dsimp only [per]; omega
    exact ⟨c,start.seq (target.seq (plus.seq (mul.seq (add.seq (Physical.skip _))))),ac,
      ⟨h.1.trans (ac.mono wd),qsum_next f i ▸ total⟩,bound⟩
  obtain ⟨first,fr,zq⟩ := zeroPair 108 v (by decide)
  have far := fr.mono (show ({108,109} : Finset ℕ)⊆D by decide)
  have ini := keepTarget input (by decide : 110≤160) th zh far
  obtain ⟨u,run,_,_,upper⟩ := Executed.times_const_path (i := 100) (k := 101) (len := rows) (t := body) per
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step _ ⟨far,by simpa using zq⟩ ini.matrix.height ini.literals.1 ini.literals.2.1
  change Executed.count (.seq (block (qset 108 0)) (.seq (times 100 101 rows body) .skip)) v ≤ _
  rw [Executed.seq first (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,
    Executed.block _ v (by simp [qset,Named.Op.lower])]
  change 2+(_+0) ≤ 7+(5+rowTime d limit+6+3*(74+60*K))*m
  calc
    _ ≤ 2+(5+(5+per)*m+0) := by omega
    _ = _ := by dsimp only [per]; ring

/-- A single score in the dense kernel takes at most one quarter of its
arithmetic debit, including row products, all normalizations and both loops. -/
theorem score_quarter (m d W : ℕ) (mr : m ≤ W) (dr : d ≤ W) (floor : 3 ≤ W) :
    4*scoreTime m d W ≤ arithmeticFee W := by
  have dim : scoreTime m d W ≤ scoreTime W W W := by
    unfold scoreTime rowTime rowOperandLimit scoreOperandLimit scoreWidth residualWidth rowWidth
    gcongr
  apply (Nat.mul_le_mul_left 4 dim).trans
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le floor
  unfold scoreTime rowTime rowOperandLimit scoreOperandLimit scoreWidth residualWidth rowWidth arithmeticFee
  ring_nf
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
