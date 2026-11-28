import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelInstallBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelWordRoom
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelNestedAsk
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageInstallExecution
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallSourceV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths SlidePlacedInstall
open SlideInstall (fullChange changedBasis projectedBasis tailChange embedded measureArg tailBasis finalChange)
open private C5.completion_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private extraTwo from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSites

private theorem installRoomAt {m d r} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (past : List Query) (side : Bool) (rd : r ≤ d) (w : Window)
    (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    ∀ rm : SlideArena.OneRoom l past r, let g := primalFrame l past r side rm
      let p := g.child.work
      LLL.limit p m r < w.hi ∧ LLL.limit p r r < w.hi ∧ LLL.limit p m (r-1) < w.hi ∧
        SlideBlock.limit p m r (r-1) < w.hi := by
  intro l rm g p
  have room := (shortCursorRoom D large ad child high past side rd w fit rm).1
  change queryBase l past r side rm+96+112*(m+d+2)^2 ≤ w.hi at room
  have addr : g.cp=queryBase l past r side rm := primalFrame_work l past r side rm
  rw [←addr] at room
  have pos : p ≤ g.cp+96+12*(m+d+2)^2 := SlideInstall.buffers_le (g.cp+96) (by omega) (by omega)
  have hr := rd.trans (Nat.le_add_left d m)
  exact shortWorkspaceLimits (by omega) (Nat.le_add_right m d) hr ((Nat.sub_le r 1).trans hr)

private theorem installWidthsOfPeak {m d S X} (a : SlidePort.Args m d)
    (peak : shortInstallPeak a ≤ S) (room : ShortWordRoom m d S X) :
    (m+d+2)*(4*visitInnerOperands a+4) ≤ X ∧ SlideTidy.costArg a.basis (finalChange a) ≤ 4*S := by
  simp only [shortInstallPeak,max_le_iff] at peak
  obtain ⟨wb,wz,wu,wa,wt,wv,we,wp,wy,wo⟩ := peak
  have updated : (C5.tidy a.basis (finalChange a)).out=LLL.updated (applyChange a.basis (finalChange a)) (finalChange a) :=
    congrArg Run.out (SlideTidy.model a.basis (finalChange a))
  have cost : SlideTidy.costArg a.basis (finalChange a) ≤ 4*S := by
    dsimp only [SlideTidy.costArg]
    rw [←updated]
    omega
  have gram := (Kern4.gramData_linear (SlideInstall.shifted a)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right wa 2))
  have bound : visitInnerOperands a ≤ 12*S+512*(m+d+2)*(S+2) := by
    dsimp only [visitInnerOperands,measureArg,SlideInstall.installed]
    omega
  refine ⟨le_trans ?_ room.gram,cost⟩
  calc
    _ ≤ (m+d+2)*(4*(12*S+512*(m+d+2)*(S+2))+4) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem shortPlacedInstall {rows cols r} (D : Mat rows cols) (large : 4 ≤ cols)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) (past : List Query)
    (H : Mat rows r) (side : Bool) (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half cols)).calls)
    (w : Window) (fit : (shortBudget₂ child D).fits w)
    (bill : (C5.primal (@basicMV) H).localOps.size ≤ (w.env 0).width)
    (pk : (C5.primal (@basicMV) H).peak.size ≤ (w.env 0).width) :
    let outer := canonical (@basicMV) (Mapped.shortArgs D) child high
    ∀ rm : SlideArena.OneRoom outer past r, let g := primalFrame outer past r side rm
      InstallWindow.Safety w SlideProgram.install (Known (inputs g.child (SlidePrimal.childArgs (@basicMV) H)
        (g.rp+5) (g.zp+r+2*(rows*r)) (past.length+1))) := by
  intro outer rm g
  let l := g.child
  let a := SlidePrimal.childArgs (@basicMV) H
  let T := tailBasis a
  let Z := finalChange a
  let x := rows+cols+2
  obtain ⟨_,_,rd,dim,dom⟩ := shortRecordDimensions D large ad H hit
  have hx : 8 ≤ x := (shortScaleBounds D large ad).1
  have ws := shortWordRoom D large ad child w fit dim (by decide : 233+17 ≤ 256)
  obtain ⟨peak,tailWidth⟩ := shortInstallBounds D large ad H hit
  obtain ⟨words,cost⟩ := installWidthsOfPeak a peak ws
  obtain ⟨lim,limD,limT,blk⟩ := installRoomAt D large ad child high past side rd w fit rm
  have hp : 257 < l.work := by placed_install_bounds l
  have unit := InstallWindow.tidy_unit a dom.positive
  have tidyWidth := Kern4.tidyWidths₂_linear a.basis Z (fullColRank_mul_intMatrix _ dom.independent Z unit)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right cost 2)).trans ws.tidy)
  rw [show C5.primal (@basicMV) H=C5.query (@basicMV) H >>= C5.install H from by unfold C5.primal; rfl] at bill pk
  apply visitPlacedInstallSource w l a _ _ _ dom
    (max_lt lim (max_lt limT (max_lt limD blk))) words
    ((Nat.size_le_size (Nat.le_add_left _ _)).trans bill) ((Nat.size_le_size (le_max_right _ _)).trans pk)
  · have full := fullColRank_mul_intMatrix H dom.independent _ (C5.completion_unit_all a.coeff)
    exact shortLLLAt D T (block_rank _ full 1 (r-1) (by have := dom.positive; omega)) l.work hp child w fit
      (show rows+(r-1)+2 ≤ x by dsimp [x]; omega) (extraTwo hx (by omega : 0<width D+2) tailWidth) (by decide)
      (short_nested_required D large ad child high H hit past side rm).2
  · have mh := (short_window_room D child high ad w ((shortBudget₂_covers child D).fits fit)).2.1
    exact Kern4.tidyRegsP₂ w a.basis Z l.work hp dom.independent unit dom.positive lim.le mh.le tidyWidth

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
