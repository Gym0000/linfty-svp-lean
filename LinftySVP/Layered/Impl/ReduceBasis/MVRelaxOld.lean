import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxTrial

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def occupiedWrites : Finset ℕ := locals 110 ∪ {190,193,194}
def inspectWrites : Finset ℕ := locals 110 ∪ {190,192,193,194}
def compareOld := qlt q metric .skip (op (.const improve 0))
def occupiedParts : List Text := [op (.add old slot one),coeffWidth old oldWidth,scoreCode target old,compareOld]

theorem compare_path {a : Memory} {x y : ℚ} (qx : Rational.Pair a 188 x) (vy : Rational.Pair a 108 y) (enabled : a 194=1) :
    ∃ b, Physical compareOld a b ∧ SameOutside {47,48,49,194,ctl} a b ∧ b 194=if x<y then 1 else 0 := by
  let ops : Ops := [.mul addr q (metric+1),.mul aux metric (q+1),.sub flag aux addr]
  let u := evalBlock ops a
  obtain ⟨eq,st,fr⟩ := qlt_path (a := q) (b := metric) qx vy (by decide) (by decide) (by decide) (by decide)
  by_cases e : x<y
  · exact ⟨u,st.seq (Physical.yes (r := flag) (eq.mpr e) (Physical.skip u)),fr.mono (by decide),by
      simpa [e] using (fr 194 (by decide)).trans enabled⟩
  · have off : ¬0 < u flag.val := fun pos => e (eq.mp pos)
    let b := u.update 194 0
    have clear : Physical (op (.const improve 0)) u b := Physical.instruction _ _ (by simp [Named.Op.lower])
    have wf := ((fr.mono (show ({47,48,49} : Finset ℕ)⊆({47,48,49,194,ctl} : Finset ℕ) by decide)).update
      (by decide : 194∈({47,48,49,194,ctl} : Finset ℕ)) 0).update (by decide : ctl∈({47,48,49,194,ctl} : Finset ℕ)) 1
    exact ⟨_,st.seq (Physical.no (r := flag) off clear),wf,by simp [b,Finsupp.update_apply,show ctl=256 from rfl,e]⟩

/-- Read, measure and score the resident vector before comparing the scores. -/
theorem occupied_prefix {m d B t p s tp a} (src : @Prices m d B t p s tp a) (w : Coeff d) (k : ℕ)
    (keyPtr : a slot.val=(k : ℤ)) (rep : CoeffAt a (k+1) w) :
    ∃ b c e, Physical (op (.add old slot one)) a b ∧ Physical (coeffWidth old oldWidth) b c ∧
      Physical (scoreCode target old) c e ∧
      (Prices B t p s tp b ∧ b old.val=((k+1 : ℕ) : ℤ) ∧ CoeffAt b (k+1) w) ∧
      MetricInput B t w target old p s tp (k+1) c ∧
      SameOutside (locals 110 ∪ {190,193}) a e ∧ e 193=(zwidth w : ℤ) ∧
      Rational.Pair e metric.val (C5.score B t w) := by
  let move : I := .add old slot one
  let b := (move.lower bank 0).eval a false
  have start := Physical.instruction move a (by simp [move,Named.Op.lower])
  have ab : SameOutside {190} a b := (SameOutside.refl _ _).update (by decide : 190∈({190} : Finset ℕ)) _
  have ptr : b old.val=((k+1 : ℕ) : ℤ) := by
    change a 192=(k : ℤ) at keyPtr
    simp [b,move,old,slot,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,keyPtr,src.literals.2.1]
  have rb := src.keep ab (by decide) (by decide)
  have bw := rep.keep (by decide : 256≤257) (ab.mono (by decide))
  obtain ⟨c,wide,bc,amount⟩ := coeffWidth_path old oldWidth (k+1) w b (by decide) (by decide) (by decide)
    (by decide) rb.literals rb.matrix.columns ptr bw
  have rc := rb.keep bc (by decide) (by decide)
  have mat : MetricInput B t w target old p s tp (k+1) c :=
    ⟨rc.matrix,rc.point,bw.keep (by decide : 256≤257) (bc.mono (by decide)),rc.ptr,
      (bc _ (by decide)).trans ptr,rc.literals⟩
  obtain ⟨e,score,ce,val⟩ := score_path B t w target old mat (by decide) (by decide)
  let W : Finset ℕ := locals 110 ∪ {190,193}
  have ae : SameOutside W a e := ((ab.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
  exact ⟨b,c,e,start,wide,score,⟨rb,ptr,bw⟩,mat,ae,(ce _ (by decide)).trans amount,val⟩

theorem occupied_path {m d B t p s tp a} (src : @Prices m d B t p s tp a) (w : Coeff d) (x : ℚ) (k : ℕ)
    (high : 257<k) (keyPtr : a slot.val=(k : ℤ)) (rep : CoeffAt a (k+1) w)
    (value : Rational.Pair a 188 x) (enabled : a 194=1) :
    ∃ u, Physical (seqs occupiedParts) a u ∧ SameOutside occupiedWrites a u ∧ u 193=(zwidth w : ℤ) ∧
      u 194=if x<C5.score B t w then 1 else 0 := by
  obtain ⟨b,c,e,start,wide,score,_,_,ae,amount,val⟩ := occupied_prefix src w k keyPtr rep
  obtain ⟨u,compare,eu,decision⟩ := compare_path (keepPair ae (by decide) (by decide) value) val
    ((ae _ (by decide)).trans enabled)
  exact ⟨_,start.seq (wide.seq (score.seq (compare.seq (Physical.skip _)))),(ae.mono (by decide)).trans (eu.mono (by decide)),
    (eu _ (by decide)).trans amount,decision⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
