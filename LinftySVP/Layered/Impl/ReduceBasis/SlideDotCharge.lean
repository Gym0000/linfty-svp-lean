import LinftySVP.Layered.Impl.ReduceBasis.SlideArrayCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArrayCost
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private ArrayKernel.top ArrayKernel.fitsDot ArrayKernel.ports ArrayKernel.setupPath from LinftySVP.Layered.Impl.ReduceBasis.ArrayDot
open private SlideMemory.cellBits from LinftySVP.Layered.Impl.ReduceBasis.SlidePaidMatrixMeter

def dotFee (n W : ℕ) := 8+(41+20*n+30*(1+n*(2*W+1))+8)

theorem widthAt {m d} (A : Mat m d) (i : Fin m) (j : Fin d) {W : ℕ} (cap : width A ≤ W) : Rational.Width (A i j) W := by
  have h := SlideMemory.cellBits A i j
  constructor
  · change (A i j).num.natAbs.size ≤ W; omega
  · change (A i j).den.size ≤ W; omega

theorem dotBound {K n} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {x y : Column} {v u : DotProduct.View} {kx ky : Fin n → K} {e : Entry} {key : K}
    (r : Port) (rn : h r=some (n : ℤ)) (vx : AtColumn l h x v kx) (vy : AtColumn l h y u ky)
    (dst : AtCell l h e key) (f g : Fin n → ℚ)
    (xf : ∀ i, a (kx i)=some (f i)) (yg : ∀ i, a (ky i)=some (g i)) (B : ℕ)
    (fw : ∀ i, Rational.Width (f i) B) (gw : ∀ i, Rational.Width (g i) B) :
    Within (dot r x y e) (l.store h a) (l.store h (Function.update a key (some (f ⬝ᵥ g)))) (dotFee n B) := by
  let s := l.store h a
  let D := 1+n*(2*B+1)
  let work : Budget := ⟨41+20*n+30*D,max 257 (max n (max (ArrayKernel.top n v) (ArrayKernel.top n u))),D⟩
  let middle : Path DotProduct.code (ArrayKernel.ports s n v u) (putPair s 10 (f ⬝ᵥ g)) := by
    refine ⟨work,∅,?_⟩
    intro w m fit rep
    obtain ⟨cap,wide⟩ := fit
    change max 257 (max n (max (ArrayKernel.top n v) (ArrayKernel.top n u)))≤w.hi at cap
    have same (i : ℕ) (hi : i < 90 ∨ 94 < i) (z : ℤ) (hz : s i=some z) : m i=z :=
      rep i z (by simp (disch := omega) [ArrayKernel.ports,Put,Function.update_apply,ite_eq_right,hz])
    have get {k : K} {z : ℚ} (hk : a k=some z) : Rational.Pair m (l.addr k) z := by
      have up := l.above k; obtain ⟨p,q⟩ := l.known h hk
      exact ⟨same _ (by omega) _ p,same _ (by omega) _ q⟩
    have head : DotProduct.Header m v u := by
      constructor <;> apply rep <;> simp [ArrayKernel.ports,Put]
    obtain ⟨t,k,st,bd,fr,pr,_⟩ := DotProduct.run v u f g (ArrayKernel.fitsDot n v vx.above (by omega))
      (ArrayKernel.fitsDot n u vy.above (by omega)) (rep _ _ (by simp [ArrayKernel.ports,Put])) head
      (fun i => vx.address i ▸ get (xf i)) (fun i => vy.address i ▸ get (yg i))
      fw gw (by omega) (by omega) wide
    have subs : DotProduct.writes ⊆ temps := by decide
    have ps : Represents s m := by
      intro i z hz
      by_cases hi : i < 90 ∨ 94 < i
      · exact same i hi z hz
      · have ht : i∈temps := by simp [temps,show ctl=256 from rfl]; omega
        change l.store h a i=some z at hz; rw [l.publicStore h a i ht] at hz; contradiction
    refine ⟨t,k,st,bd,by simpa using fr.mono subs,?_⟩
    intro i z hz
    by_cases hn : i=10 <;> by_cases hd : i=11 <;> simp_all [putPair,Put,pr.num,show t 11=(f ⬝ᵥ g).den from pr.den]
    exact (represents_frame (l.publicStore h a) ps (fr.mono subs)) i z hz
  have first := Within.ofStraight (ArrayKernel.setupPath a r rn vx vy) (show SlideStraightCost.price (block (dotSetup r x y))=some 8 from rfl)
  have last := Within.ofStraight (Nonempty.intro (writeCell (a := a) dst (f ⬝ᵥ g))) (show SlideStraightCost.price (block (savePair e 10 11))=some 8 from rfl)
  have inner : Within DotProduct.code (ArrayKernel.ports s n v u) (putPair s 10 (f ⬝ᵥ g)) (41+20*n+30*D) := ⟨middle,le_rfl⟩
  exact first.seq (inner.seq last)

theorem tabulate {K m d} [DecidableEq K] (v : Plane K m d) (l : Layout K) (h : Headers)
    (cols rows : Counter) (old : Grid K) (y : Fin m → Fin d → ℚ) (body : Text) (C : ℕ) (dc : h cols.length=some (d : ℤ))
    (cf : h cols.index=none ∧ h cols.left=none)
    (rh : ∀ j : Fin d, let a := cols.env h d j.val
      a rows.length=some (m : ℤ) ∧ a rows.index=none ∧ a rows.left=none)
    (cell : ∀ (j : Fin d) (r : Fin m),
      let g := v.paint old y (ordinal r j)
      let hdr := rows.env (cols.env h d j.val) m r.val
      Within body (l.store hdr g) (l.store hdr (Function.update g (v.key r j) (some (y r j)))) C) :
    Within (cols.code (rows.code body)) (l.store h old) (l.store h (v.paint old y (d*m))) (5+(5+(C+6)*m+6)*d) := by
  have outer := counter cols l h (fun i => v.paint old y (i*m)) d (5+(C+6)*m) (rows.code body) dc cf.1 cf.2
  apply (by simpa [v.start] using outer : _ → _)
  intro j
  obtain ⟨dim,ef,eg⟩ := rh j
  rw [Nat.add_mul,Nat.one_mul]
  apply (counter rows l _ (fun i => v.paint old y (j.val*m+i)) m C body dim ef eg)
  intro r
  have z := cell j r
  dsimp only at z
  rw [v.step old y r j] at z
  simpa only [ordinal,Nat.add_assoc] using z

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArrayCost
