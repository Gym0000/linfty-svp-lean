import LinftySVP.Layered.Impl.ReduceBasis.KernGram
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeWidthsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5 Kern FasterSVP.GDD26

private theorem scaleB {K} [DecidableEq K] {T X W : ℕ} {l : Layout K} {h : Headers} {a : Grid K} {e f i j}
    (E : Env T X l h) (src : AtCell l h e i) (dst : AtCell l h f j) (factor : Port)
    (q : ℚ) (z : ℤ) (read : a i=some q) (reg : h factor=some z) (wq : Rational.Width q W)
    (wz : Rational.Width (z:ℚ) W) (wr : Rational.Width (q*(z:ℚ)) X) (wide : 2*W+1≤X) :
    BRow T X l h (LLL.scaleCell e f factor) a (Function.update a j (some (q*(z:ℚ)))) (87+60*W) := by
  let s := l.store h a
  let u := putPair s 10 q
  let b : Ops := [.const 130 0,.add 12 factor.reg 130,.const 13 1]
  have high := factor.high
  have diff : factor.reg.val≠10 ∧ factor.reg.val≠11 ∧ factor.reg.val≠130 := by omega
  have ok : Ready b u := by
    simp [b,Ready,Named.Op.lower,bank,Access.ready,after,access,access.bin,Put,word,u,putPair,s,reg,diff]
  have zr : bits z≤X := by have e := wz.num; rw [Rat.num_intCast] at e; omega
  have hT := E.hT
  have add : BPath T X (block b) u (putPair u 12 (z:ℚ)) 3 := by
    apply ofBlock ok (by omega)
    · simp [b,BlockBd,after,access,access.bin,word,u,putPair,s,reg,diff,Put]
      have lt := factor.reg.isLt
      have hX := E.hX
      bd_close
    · have sub := Included.add (s := u) 0 (show u 130=none by simp [u,putPair,Put,s,l.publicStore h a 130 (by decide)])
      simpa [Included,b,outBlock,after,access,access.bin,putPair,word,Put,u,s,reg,diff] using (sub.put 12 z).put 13 1
  have lhs : ArrayKernel.Known (putPair u 12 (z:ℚ)) 10 q := by simp [ArrayKernel.Known,u,putPair,Put]
  let raw := rational .mul q (z:ℚ) lhs (pair_known u 12 (z:ℚ))
  let next := putPair (finish (putPair u 12 (z:ℚ))) 10 (q*(z:ℚ))
  have multiply : BPath T X (Rational.code .mul) (putPair u 12 (z:ℚ)) next (68+60*W) :=
    ⟨raw,rational_bd .mul q _ _ _ wq wz E.hT wide⟩
  have clean : finish (putPair u 12 (z:ℚ))=s := by
    funext k; by_cases hot : k∈temps
    · simp [finish,hot,s,l.publicStore h a k hot]
    · have ne (i : ℕ) (hit : i∈temps) : k≠i := fun eq => hot (eq ▸ hit)
      simp [finish,hot,u,putPair,Put,ne 10 (by decide),ne 11 (by decide),ne 12 (by decide),ne 13 (by decide)]
  have write : BPath T X (block (savePair f 10 11)) next (l.store h (Function.update a j (some (q*(z:ℚ))))) 8 := by
    dsimp only [next]; rw [clean]; exact writeB E dst _ wr
  exact ((fetchB E src read (width_mono wq (by omega))).seq (add.seq (multiply.seq write))).mono (by omega)

theorem prefixWidth {m d} (B : Mat m d) (rank : FullColRank B) {k : ℕ} (hk : k≤d) :
    Rational.Width (prefixVolume (denominator B) B k) (volumeWidth B) := by
  obtain ⟨v,_,eq,le⟩ := prefixInteger B rank hk
  have sz : v.size≤6*width B*d+1 := Nat.size_le.mpr (le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [eq]
  refine ⟨?_,?_⟩
  · rw [Rat.num_natCast]; change v.size≤_; unfold volumeWidth; omega
  · rw [Rat.den_natCast]; change 1≤_; unfold volumeWidth; omega

def productSteps (q W : ℕ) := 10+Kern.loopSteps q ((92+60*W)+(87+60*W))

/-- The entire running prefix product, including both normalized multiplications
and the closed counter. Only its actual operand width is used for the fee. -/
theorem productB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (q : ℕ) (bound : q≤d) (ix : h 22=some (q:ℤ)) (scale : h 32=some ((denominator a.basis:ℤ)*denominator a.basis))
    (free : Gram.Free count h) (sq : ∀ j, a.square j=some (gsSq a.basis j))
    (rank : FullColRank a.basis) (E : Env T X (Gram.layout p m d hp bg) h) (qT : q≤T)
    (wide : 2*volumeWidth a.basis+1≤X) :
    let l := Gram.layout p m d hp bg
    BRow T X l h core a.grid (powered a (denominator a.basis) q).grid (productSteps q (volumeWidth a.basis)) := by
  intro l
  let B := a.basis
  let D := denominator B
  let W := volumeWidth B
  let state := powered a D
  have wx : W≤X := by change 2*W+1≤X at wide; omega
  have init : BRow T X l h (literal 1 Gram.ratioCell) a.grid (state 0).grid 10 := by
    simpa only [state,powered,LLL.vol_zero,Int.cast_one,Gram.updateRatio] using
      (literalB (a := a.grid) E s.ratioAt 1 (by rw [bits_one]; omega))
  apply init.seq
  apply counterB count l h (fun k => (state k).grid) q stepCode _ ix free.1 free.2 E.hT qT E.hX
  intro i
  let j : Fin d := i.castLE bound
  let hh := count.env h q i.val
  let st := s.counter count (by decide) (by decide) q i.val
  have E' := E.counter count qT i.isLt.le
  have col : hh 16=some (j.val:ℤ) := by simp [hh,j,count,Counter.env]
  have ds : hh 32=some ((D:ℤ)*D) := by simp [hh,D,B,count,Counter.env,scale]
  let x := prefixVolume D B j.val
  let y := gsSq B j
  let t := {a with ratio := some (x*y)}
  obtain ⟨xw,yw,pw,dw⟩ := operands B rank j
  have first : BRow T X l hh (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell)
      (state j.val).grid t.grid (92+60*W) := by
    simpa only [Gram.updateRatio,Rational.Kind.value,hh,t,y,state,powered] using
      (binaryB (a := (state j.val).grid) E' .mul st.ratioAt (st.sqAt col) st.ratioAt
        (show (state j.val).ratio=some x from rfl) (sq j) xw yw (width_mono pw wx) wide)
  have dw' : Rational.Width (((D:ℤ)*D:ℤ):ℚ) W := by simpa only [Int.cast_mul,Int.cast_natCast] using dw
  have wr : Rational.Width ((x*y)*(((D:ℤ)*D:ℤ):ℚ)) X := by
    simpa only [Int.cast_mul,Int.cast_natCast,LLL.vol_step,x,y] using
      (width_mono (prefixWidth B rank (Nat.succ_le_of_lt j.isLt)) wx)
  have last := scaleB (a := t.grid) E' st.ratioAt st.ratioAt 32 (x*y) _ rfl ds pw dw' wr wide
  have next : BRow T X l hh (LLL.scaleCell Gram.ratioCell Gram.ratioCell 32) t.grid (state (j.val+1)).grid (87+60*W) := by
    simpa only [Gram.updateRatio,Int.cast_mul,Int.cast_natCast,state,powered,LLL.vol_step,t,x,y,B] using last
  exact first.seq next

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
