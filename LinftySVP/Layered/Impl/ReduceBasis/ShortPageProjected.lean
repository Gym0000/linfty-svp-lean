import LinftySVP.Layered.Impl.ReduceBasis.ShortPageProjection
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSlideWidths

/-! The complete exact projection stage on the original parent page. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort
open FasterSVP.GDD26 Preprocessing

theorem project_page {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    let r := C5.slide (@exactMV) B k
    ∀ w, (Placements.pageBudget a fp 0).fits w → ∀ u,
      WithHistory l (live l low B r) r.calls u →
      ∃ v n, Steps w (seqs projectTexts) u v n ∧ SameOutside (projectArea l) u v ∧
        WithHistory l (planes l (@exactMV) B++live l low B r) r.calls v := by
  intro B k l r w fit
  have hx := C5.Widths.two a
  have kd := (block_range large).2.2
  have kn : k ≤ a.n := kd.trans (Nat.sub_le ..)
  have room := (numerical_in_page reach j large fp high).trans fit.1
  change l.work+100*(a.n+2)^2 ≤ w.hi at room
  obtain ⟨ll,bl⟩ := numerical_offset l le_rfl (Nat.sub_le ..) kn
  have mh : a.n < w.hi := by nlinarith
  have kh : k < w.hi := by omega
  have twice : 2*k ≤ w.hi := by nlinarith
  have std : stdWidth a ≤ (w.env 0).width := by
    have z := fit.2
    change stdWidth a+addressBits (fp+page a.n a.S)+2 ≤ _ at z
    omega
  obtain ⟨unit,wc,wu⟩ := returned_widths reach j large
  have wb : width B ≤ (C5.Widths.scale a)^530 :=
    C5.Widths.raise hx (C5.Widths.projected_power reach j) (by decide)
  have wa : (C5.Widths.scale a)^530 ≤ (w.env 0).width :=
    (C5.Widths.std le_rfl (by decide : 530 ≤ 1536)).trans std
  have dot := (C5.Widths.std (C5.Widths.dot_power hx ((Nat.sub_le a.n j.val).trans (C5.Widths.dimension a))
    (le_refl ((C5.Widths.scale a)^530))) (by decide)).trans std
  have gs := gram_operands (applyChange B r.out)
    (fullColRank_mul_intMatrix B (C5.Widths.projected_rank reach j) r.out unit)
  have wd := gram_widths_std (applyChange B r.out) le_rfl (Nat.sub_le ..) (by decide : 530+56 ≤ 1536) wc
  have actual : Kern.Widths a.n (gramData (applyChange B r.out)) (w.env 0).width :=
    ⟨wd.one,wd.le.trans std,wd.bin.trans std,wd.dot.trans std,wd.rnd.trans std⟩
  apply project_history w B l low
  exact projectP w l B r.out ((C5.Widths.scale a)^530) (gramData (applyChange B r.out))
    (by omega) mh (by omega) kh twice (ll.trans_le room) (bl.trans_le room) (C5.Widths.entry_of_width B wb)
    (C5.Widths.entry_of_width _ wu) wa dot
    (fun i j => Kern.width_mono (C5.Widths.entry_of_width _ (C5.Widths.std wc (by decide)) i j) std)
    actual gs

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
