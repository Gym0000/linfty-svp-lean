import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26

/-- Accumulate a squared norm after the caller has supplied the two row reads. -/
theorem scoreRows {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) {v : Memory}
    (height : v rows.val=(m : ℤ)) (literals : Literals v)
    (read : ∀ (i : Fin m) (a : Memory), SameOutside (locals 110) v a → a 100=(i.val : ℤ) →
      ∃ u y, Physical (positionRow 100 zr) a u ∧ Physical (getQ 102 tr 100) u y ∧
        SameOutside (locals 100) a u ∧ SameOutside (pairWrites 102) u y ∧
        Rational.Pair y 90 (position B z i) ∧ Rational.Pair y 102 (t i)) :
    ∃ u, Physical (scoreCode tr zr) v u ∧ SameOutside (locals 110) v u ∧ Rational.Pair u 108 (C5.score B t z) := by
  let D := locals 110
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := (t i+position B z i)^2
  let row := seqs [positionRow 100 zr,getQ 102 tr 100,qbin .add 104 102 rowValue,
    qbin .mul 106 104 104,qbin .add metric metric 106]
  obtain ⟨first,fr,zq⟩ := zeroPair 108 v (by decide)
  have far := fr.mono (show ({108,109} : Finset ℕ)⊆D by decide)
  have wd : W⊆D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have la := local_literals far literals
  obtain ⟨u,run,frame,ans⟩ := framedTimes 100 101 rows row m D W (fun j b => Rational.Pair b 108 (qsum f j))
    far (by simpa using zq) ((fr _ (by decide)).trans height) la.1 la.2.1
    (fun _ _ _ g => keepPair g (by decide) (by decide)) (fun i a prior acc ix => by
      obtain ⟨u,y,start,target,fu,fy,prod,pt⟩ := read i a prior ix
      have uy : SameOutside W a y := (fu.mono (by decide)).trans (fy.mono (by decide))
      have light {b : Memory} (f : SameOutside W a b) := local_literals (prior.trans (f.mono wd)) literals
      obtain ⟨g,plus,fg,res⟩ := qbinAt .add 104 102 90 (light uy) pt prod
      have ag := uy.trans (fg.mono (by decide))
      obtain ⟨b,mul,fb,square⟩ := qbinAt .mul 106 104 104 (light ag) res res
      have ab := ag.trans (fb.mono (by decide))
      have kept := keepPair fb (by decide) (by decide) (keepPair fg (by decide) (by decide)
        (keepPair fy (by decide) (by decide) (keepPair fu (by decide) (by decide) acc)))
      have sq : Rational.Pair b 106 (f i) := by simpa [f,Rational.Kind.value,pow_two] using square
      obtain ⟨c,add,fc,total⟩ := qbinAt .add 108 108 106 (light ab) kept sq
      exact ⟨c,start.seq (target.seq (plus.seq (mul.seq (add.seq (Physical.skip _))))),ab.trans (fc.mono (by decide)),qsum_next f i ▸ total⟩) (writes := wd)
  exact ⟨_,first.seq (run.seq (Physical.skip _)),frame,by simpa [f,C5.score,normSq] using ans⟩

theorem score_path {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) {p s tp zp v}
    (input : MetricInput B t z tr zr p s tp zp v) (th : 110≤tr.val) (zh : 110≤zr.val) :
    ∃ u, Physical (scoreCode tr zr) v u ∧ SameOutside (locals 110) v u ∧ Rational.Pair u 108 (C5.score B t z) := by
  apply scoreRows B t z tr zr input.matrix.height input.literals
  intro i a fr ix
  exact metric_inputs (input.keep (by decide) th zh fr) (by omega) (by omega) i ix

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
