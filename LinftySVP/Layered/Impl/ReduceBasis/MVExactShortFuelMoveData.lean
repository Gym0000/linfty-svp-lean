import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveSites
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelWordRoom

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths SlideGramSize FasterSVP.GDD26.A4Math
open private C5.SlideState from LinftySVP.Layered.Proofs.C5.Cost
open private stateWidths from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCandidateVisit
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

theorem shortActiveBlock {m d i r} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (U : Change d) (state : C5.SlideState D U (shortHeight D)) (inside : i+r ≤ d) :
    width (C5.block (applyChange D U) i r) ≤ (m+d+2)^13*(width D+2) :=
  (shortBlockWidths D large ad U state inside).1

def shortMovePeak {m d} (B : Mat m d) (U : Change d) (i r : ℕ) (side : Bool) :=
  let C := applyChange B U
  let M := C5.block C i r
  let t := SlideMove.subRun (@basicMV) M side
  let E := embed (d := d) i t.out
  let Z := combine U E
  let Y := applyChange B Z
  max (width B) (max (width C) (max (width M) (max (width (intMatrixRat U)) (max (width (intMatrixRat t.out))
    (max (width (intMatrixRat E)) (max (width (intMatrixRat Z)) (max (width Y) (width (intMatrixRat (C5.tidy B Z).out)))))))))

theorem shortMoveData {m d i r w side past} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (U : Change d) (v : ShortMoveSite w D U past i r side) :
    shortMovePeak D U i r side ≤ (m+d+2)^161*(width D+2) := by
  let x := m+d+2
  let C := applyChange D U
  let M := C5.block C i r
  let t := SlideMove.subRun (@basicMV) M side
  let E := embed (d := d) i t.out
  let Z := combine U E
  let Y := applyChange D Z
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hm : m ≤ x := by dsimp [x]; omega
  have hd : d ≤ x := by dsimp [x]; omega
  have hr := (Nat.le_add_left r i).trans v.inside
  have mr : FullColRank M := block_rank C (fullColRank_mul_intMatrix D ad.independent U v.state.1) i r v.inside
  obtain ⟨wc,wu,_⟩ := stateWidths D ad U v.state
  have out := (stateWidths D ad _ v.result).2.1
  have eq : (moveAt (@basicMV) D U i r side).out=(C5.tidy D Z).out := by rw [SlideMove.model]
  rw [eq] at out
  apply linearize (W := width D) (k := 160) hx
  intro e wd
  have mw : width M ≤ x^(e+16) := shortWidthPower (k := 13) hx wd (shortActiveBlock D large ad U v.state v.inside)
  have uw : width (intMatrixRat U) ≤ x^(e+112) := shortWidthPower (k := 109) hx wd wu
  have tbound := shortSubPower (@basicMV) M mr (by have := v.two; omega) (basic_exact _) hx hm (hr.trans hd) mw side
  have embd := embed_power (d := d) hx i t.out hd tbound
  have comb : width (intMatrixRat Z) ≤ x^(e+136) := by
    simpa only [Z,combine,intMatrixRat,Matrix.map_mul,show max (e+112) (e+94)=e+112 by omega,Nat.add_assoc] using
      product_power hx (intMatrixRat U) (intMatrixRat E) hd hd hd uw embd
  have wy : width Y ≤ x^(e+160) := by
    change width (D * intMatrixRat Z) ≤ _
    simpa only [show max e (e+136)=e+136 by omega,Nat.add_assoc] using product_power hx D (intMatrixRat Z) hm hd hd wd comb
  simp only [shortMovePeak,max_le_iff]
  exact ⟨raise hx wd (by omega),raise hx (shortWidthPower (k := 109) hx wd wc) (by omega),raise hx mw (by omega),raise hx uw (by omega),
    raise hx tbound (by omega),raise hx embd (by omega),raise hx comb (by omega),wy,raise hx (shortWidthPower (k := 109) hx wd out) (by omega)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
