import LinftySVP.Layered.Impl.ReduceBasis.Kern3ShortPage
import LinftySVP.Layered.Impl.ReduceBasis.KernDualOpening
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPageWidths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26 C5.Widths ShortPage
open private C5.SlideState from LinftySVP.Layered.Proofs.C5.Cost
open private ShortPage.move_state_widths ShortPage.move_limits from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow
open private ShortPage.fee_word from LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk

/-- The initialized dual frame, its pre-call numerical interval, and the paid post-call interval. -/
def PageRules {m d past} (w : Window) (l : SlidePrimal.Layout m d past) (M : Mat m d) : Prop :=
  let o : Oracle := @exactMV
  let q := C5.primal o (reverseDual M)
  Top.PFrag w (seqs (SlideCalls.enterNested::SlideDualMove.allocs.map SlideFrame.Action.text)) (SlideDualMove.startArea l)
    (SlidePrimal.entry l M) (SlideDualMove.ready l M) 188 ∧
  Top.PFrag w (seqs SlideDualMove.beforeTexts) (SlideDualMove.beforeArea l) (SlideDualMove.ready l M)
    (fun u => SlideMemory.Known (SlideDualMove.before l M) u ∧ SlideDurable.Packed u past l.desc l.data)
    (SlideDualMove.beforeFee l M) ∧
  Top.PFrag w (seqs SlideDualMove.lastTexts) (SlideDualMove.lastArea l)
      (fun u => SlideMemory.Known (SlideDualMove.after o M l) u ∧ SlideDurable.Packed u (past++q.calls) l.desc l.data)
      (SlideSingle.returned l (C5.dualMove o M)) (SlideBudget.actual (SlideDualMove.finish o M l))

theorem pageRules {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A) (j : Fin a.n)
    (large : 64≤a.n-j.val) (fp : ℕ) (high : 257<fp) (past : List Query) (i r : ℕ)
    (pos : 0<r) (inside : i+r ≤ a.n-j.val) (U : Change (a.n-j.val)) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let d := a.n-j.val
    let k := blockLength d
    let outer := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let M := C5.block (applyChange B U) i r
    let run := C5.dualMove (@exactMV) M
    C5.SlideState B U (2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))) →
    SlideHistory.record (@exactMV) (reverseDual M) ∈ (shortVia (@exactMV) B k).calls →
    ∀ room : SlideArena.OneRoom outer past r, let l := (SlideArena.moveLayout outer past r true room).child
    ∀ w, (Placements.pageBudget a fp 0).fits w → run.localOps.size ≤ (w.env 0).width →
      run.peak.size ≤ (w.env 0).width → PageRules w l M := by
  intro B d k outer M run state hit room l w fit bill peak
  let C := applyChange B U
  let x := scale a
  have hx := two a
  have hm := dimension a
  have dn : d ≤ a.n := Nat.sub_le ..
  have rn : r ≤ a.n := by dsimp only [d] at dn; omega
  have dr := dn.trans hm
  have rr := rn.trans hm
  have cr : FullColRank C := fullColRank_mul_intMatrix B (projected_rank reach j) U state.1
  have mr : FullColRank M := block_rank C cr i r inside
  have wc := (ShortPage.move_state_widths reach j k U state).1
  have wm : width M ≤ x^578 := block_power (k := 530) hx C cr hm dr wc i r inside
  have wr : width (reverseDual M) ≤ x^618 := reverse_dual_power (e := 578) hx M mr hm rr wm
  have arg : SlideDualMove.firstWidth M ≤ x^619 := C5.Widths.add (i := 578) (j := 618) hx wm wr
  have top : SlideDualMove.work l ≤ queryBase outer past r true room := by
    change SlideDualMove.work l ≤ SlideDualMove.work l+96
    omega
  have offset := top.trans (query_offset reach j large fp high past r true rn room)
  let N := a.n+a.S+2
  have hn : a.n ≤ N := by dsimp [N]; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have extra : 100*(a.n+2)^2 ≤ N^1901 := by c5_matrix_bound hN
  have cap := (nested_room_degree a.n a.S fp (SlideDualMove.work l) _ 1901 (by decide) offset
    (extra.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^a.n)))).trans fit.1
  change SlideDualMove.work l+100*(a.n+2)^2 ≤ w.hi at cap
  have first := (ShortPage.move_limits (SlideDualMove.work l) le_rfl rn rn).1.trans_le cap
  have square := (ShortPage.move_limits (SlideDualMove.work l) rn rn rn).1.trans_le cap
  have dim : a.n < w.hi := by nlinarith only [cap]
  have ww := std_in_page fit
  refine ⟨openP w l M (by omega) dim.le (rn.trans dim.le),beforePackedP w l M mr first dim (rn.trans_lt dim)
    (widthsOfPower (a := a) (e := 578) M mr hm rr wm (by decide) ww) ((C5.Widths.std (a := a) (k := 619) arg (by decide)).trans ww)
    ((ShortPage.fee_word (a := a) _ (raise hx arg (by decide))).trans ww),?_⟩
  exact lastPackedP w (@exactMV) M l (SlideOracleV2.admissible_of_rank M pos mr)
    (max_lt first square) dim (lastWidthsOfPower M mr pos hm rr wm ww bill peak)
    (Kern3.shortDualLLLRegsP w reach j large M mr hit (by dual_layout l) first.le fit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
