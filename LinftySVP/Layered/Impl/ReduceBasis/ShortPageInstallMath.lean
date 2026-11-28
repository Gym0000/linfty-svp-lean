import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedChild
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPageMath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open C5.Widths SlideInstall
open private C5.completion_unit_all C5.combine_unit C5.embed_unit from LinftySVP.Layered.Proofs.C5.Slide

structure InstallPowers {m d} (a : Input) (arg : SlidePort.Args m d) : Prop where
  coeff : zwidth arg.coeff ≤ (scale a)^507
  completed : width (intMatrixRat (C5.completion arg.coeff)) ≤ (scale a)^523
  shifted : width (SlideInstall.shifted arg) ≤ (scale a)^547
  tail : width (tailBasis arg) ≤ (scale a)^595
  reduced : width (intMatrixRat (lll (tailBasis arg)).out) ≤ (scale a)^653
  embed : width (intMatrixRat (C5.embed (d := d) 1 (lll (tailBasis arg)).out)) ≤ (scale a)^671
  product : width (intMatrixRat (finalChange arg)) ≤ (scale a)^695
  current : width (applyChange arg.basis (finalChange arg)) ≤ (scale a)^719
  result : width (intMatrixRat (C5.tidy arg.basis (finalChange arg)).out) ≤ (scale a)^527

theorem installPowers {c : TourRequest} (v : MoveSite c) :
    let arg := SlidePrimal.childArgs (@exactMV) v.operand
    InstallPowers c.a arg := by
  intro arg
  let B := v.operand
  let x := scale c.a
  let M := C5.completion arg.coeff
  let T := tailBasis arg
  let t := C5.lll T
  let E := embed (d := v.r) 1 t.out
  have hx := two c.a
  have hm := dimension c.a
  have hd : v.r ≤ x := (Nat.le_add_left ..).trans (v.inside.trans ((Nat.sub_le ..).trans hm))
  have hit : SlideHistory.record (@exactMV) B ∈ c.hist := by
    obtain ⟨rest,eq⟩ := v.recordPrefix
    rw [←eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have wb : width B ≤ x^467 := tour_query_width c.reach c.j c.large _ hit
  have dom := short_queries_admissible c.reach c.j c.large _ (nested_query_mem v.recordPrefix)
  have full : FullColRank B := dom.independent
  have pos : 0<v.r := dom.positive
  have z := exact_coeff_power hx B full pos hm hd wb
  have cm : width (intMatrixRat M) ≤ x^523 := completion_power hx arg.coeff pos hd z
  have y : width (SlideInstall.shifted arg) ≤ x^547 := by
    change width (B * intMatrixRat M) ≤ (scale c.a)^547
    simpa only [show max 467 523+24=547 by decide] using
      product_power hx B (intMatrixRat M) hm hd hd wb cm
  have yf := fullColRank_mul_intMatrix B full M (C5.completion_unit_all _)
  have wt : width T ≤ x^595 := block_power hx _ yf hm hd y 1 _ (by omega)
  have wv : width (intMatrixRat t.out) ≤ x^653 :=
    (lll_output_power hx T (block_rank _ yf 1 _ (by omega)) hm ((Nat.sub_le ..).trans hd) wt).2
  have we : width (intMatrixRat E) ≤ x^671 := embed_power hx 1 t.out hd wv
  have wu : width (intMatrixRat (finalChange arg)) ≤ x^695 := by
    simpa only [finalChange,installed,combine,intMatrixRat,Matrix.map_mul,show max 523 671+24=695 by decide,M,E,t,T] using
      product_power hx (intMatrixRat M) (intMatrixRat E) hd hd hd cm we
  have wa : width (applyChange B (finalChange arg)) ≤ x^719 := by
    simpa only [C5.applyChange_eq,show max 467 695+24=719 by decide] using product_power hx B _ hm hd hd wb wu
  have eq : (C5.primal (@exactMV) B).out=(C5.tidy B (finalChange arg)).out := by
    rw [show (C5.primal (@exactMV) B).out=(C5.install B (exactMV B).out).out by simp only [C5.primal,Bind.bind,C5.query]]
    change (C5.install arg.basis arg.coeff).out = (C5.tidy arg.basis (finalChange arg)).out
    rw [SlideInstall.install_model]
  exact ⟨z,cm,y,wt,wv,we,wu,wa,eq ▸ KernDual.primalChangePower hx B full pos hm hd wb⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
