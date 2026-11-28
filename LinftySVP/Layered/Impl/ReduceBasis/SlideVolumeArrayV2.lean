import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeCoreV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFuelFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Kern FasterSVP.GDD26

open private SlideVolume.preparePath from LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

def tailSteps {m d} (B : Mat m d) (q : ℕ) := denSteps m d+(1+(productSteps q (volumeWidth B)+
  (10+((13+5*(bits (prefixVolume (denominator B) B q).num))+2))))

private theorem tailPaid {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (q : ℕ) (bound : q≤d) (ix : h 22=some (q : ℤ)) (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h)
    (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    SlideOracleV2.Admissible a.basis → Env T X (Gram.layout p m d hp bg) h → q≤T →
    denominator a.basis ≤ T → denominator a.basis*denominator a.basis ≤ T → 2*volumeWidth a.basis+1≤X →
    let l := Gram.layout p m d hp bg
    Within code (l.store h a.grid) (l.store (outHeaders h a.basis q) (powered a (denominator a.basis) q).grid)
      (tailSteps a.basis q) := by
  intro rank E qT dT squareT wide l
  let D := denominator a.basis
  let P := prefixVolume D a.basis q
  let h₁ := Function.update h (31 : Port) (some (D : ℤ))
  let h₂ := Function.update h₁ (32 : Port) (some ((D : ℤ)*D))
  let h₃ := Function.update h₂ (45 : Port) (some P.num)
  let h₄ := Function.update h₃ (46 : Port) (some (bits P.num : ℤ))
  let g := powered a D q
  have den := denominatorPaid hp bg s a fr fc
  obtain ⟨mul⟩ := arithPath l a.grid [.mul 32 31 31] h₁ (by simp [defined,Arith.ready,h₁])
  have mul' : Path (ArrayKernel.arithmetic [.mul 32 31 31]) (l.store h₁ a.grid) (l.store h₂ a.grid) := by
    simpa [h₂,h₁,result,Arith.update,Arith.val,Arith.dst] using mul
  let st := LLL.updatedStatic (LLL.updatedStatic s 31 (by decide) (D : ℤ)) 32 (by decide) ((D : ℤ)*D)
  have E' : Env T X l h₂ := by
    dsimp only [h₂,h₁]
    rw [←Nat.cast_mul]
    exact (E.set 31 D dT).set 32 (D*D) squareT
  have vol := productB hp bg st a q bound (by simp [h₂,h₁,ix]) (by simp [h₂,D])
    (by simpa [count,h₂,h₁,Gram.Free,Gram.cols] using fc) sq rank.independent E' qT wide
  let read := readFieldPath (l := l) (h := h₂) (a := g.grid) st.ratioAt false 45 P rfl
  have raw : Path (readField Gram.ratioCell false 45) (l.store h₂ g.grid) (l.store h₃ g.grid) := read
  have countBits := bitsPaid l h₃ g.grid 45 46 P.num (by simp [h₃])
  obtain ⟨add⟩ := arithPath l g.grid fuelOps h₄ (by
    simp [fuelOps,defined,Arith.ready,Arith.update,Arith.dst,h₄])
  have ret : result fuelOps h₄=outHeaders h a.basis q := by
    simp [fuelOps,result,Arith.update,Arith.dst,Arith.val,outHeaders,fuel,h₄,h₃,h₂,h₁,D,P,bits]
    rfl
  rw [ret] at add
  have mulPaid := Within.ofStraight ⟨mul'⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic [.mul 32 31 31])=some 1 from rfl)
  have take := Within.ofStraight ⟨raw⟩ (show SlideStraightCost.price (readField Gram.ratioCell false 45)=some 10 from rfl)
  have finish := Within.ofStraight ⟨add⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic fuelOps)=some 2 from rfl)
  obtain ⟨run,price⟩ := vol
  exact den.seq (mulPaid.seq ((show Within core _ _ _ from ⟨run,price.steps⟩).seq (take.seq (countBits.seq finish))))

theorem gramEnv {p m d q T X : ℕ} (hp : 257<p) (bg : Store) (lim : Gram.limit p m d≤T)
    (qT : q≤T) (hX : T.size≤X) : Env T X (Gram.layout p m d hp bg) (heads p m d q) := by
  have layout := lim
  simp only [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] at layout
  refine ⟨HeadOK.update ?_ 22 q qT,?_,by omega,hX⟩
  · intro f z hz
    unfold Gram.headers at hz
    split at hz <;> simp only [Option.some.injEq,reduceCtorEq] at hz <;> subst hz <;>
      refine ⟨_,rfl,?_⟩ <;> (try simp only [Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]) <;> omega
  · intro k
    have b := Gram.limitKey hp k
    change (Gram.layout p m d hp).addr k+2≤T
    omega

def arraySteps {m d} (B : Mat m d) (k : ℕ) := 15+(gramSteps m d (SlideGramSize.gramWidth B)+tailSteps B (d-k))

/-- Full-rank volume array, from the actual descriptor setup through GS, the
denominator and normalized prefix product, the numerator-bit loop, and the fuel store. -/
theorem arrayPaid {p m d} (hp : 257<p) (bg : Store) (B : Mat m d) (k : ℕ) (ad : SlideOracleV2.Admissible B) :
    let q := d-k
    let l := Gram.layout p m d hp bg
    Within arrayCode (l.store (inputHeads p m d k) (Gram.Data.start B).grid)
      (l.store (outHeaders (heads p m d q) B q) (powered (Gram.stage B d) (denominator B) q).grid)
      (arraySteps B k) := by
  intro q l
  let h := heads p m d q
  let g := Gram.stage B d
  let W := SlideGramSize.gramWidth B
  let V := volumeWidth B
  let D := denominator B
  let T := Gram.limit p m d+D+D*D+m+d
  let X := T.size+(1+m*(2*W+1))+(3*W+2)+(2*V+1)
  have one : 1≤W := by dsimp [W,SlideGramSize.gramWidth]; have h := Nat.one_le_pow 2 (C5.width B+2) (by omega); omega
  have wd : Widths m W X := by refine ⟨one,?_,?_,?_,?_⟩ <;> dsimp only [X] <;> omega
  have E := gramEnv (m := m) (d := d) (q := q) hp bg (T := T) (X := X) (by dsimp [T]; omega)
    (by dsimp [q,T]; omega) (by dsimp [X]; omega)
  have st : Gram.Static p m d h := by constructor <;> rfl
  have init := Within.ofStraight (SlideVolume.preparePath l (Gram.Data.start B).grid p m d k)
    (show SlideStraightCost.price prepare=some 15 from rfl)
  have table : Kern.BRow T X l h Gram.code (Gram.Data.start B).grid g.grid (gramSteps m d W) := by
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    exact tableB E wd st B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (SlideGramSize.gramOperands B ad.independent)
      (by dsimp [T]; omega) (by dsimp [T]; omega) (by dsimp [T]; omega)
  have tail := tailPaid hp bg st g q (Nat.sub_le ..) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (by intro j; simp [g,Gram.stage]) ad E (by dsimp only [T,q]; omega) (by change D≤T; dsimp [T]; omega)
    (by change D*D≤T; dsimp [T]; omega) (by change 2*V+1≤X; dsimp [X]; omega)
  obtain ⟨run,price⟩ := table
  exact init.seq ((show Within Gram.code _ _ _ from ⟨run,price.steps⟩).seq tail)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
