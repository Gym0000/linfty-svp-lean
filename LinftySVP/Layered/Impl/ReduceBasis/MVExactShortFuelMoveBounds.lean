import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelKernel
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSweep
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveSizes
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort ShortPage Preprocessing FasterSVP.GDD26
open C5.Widths SlideGramSize
open private C5.columnBound_mono C5.input_columns C5.move_local_gs C5.reduced_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.tidy_out C5.install_out C5.change_combine from LinftySVP.Layered.Proofs.C5.Slide
open private extraTwo from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSites
open private ShortPage.move_limits ShortPage.move_offset from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow
attribute [local irreducible] C5.moveAt C5.primal C5.dualMove C5.tidy C5.lll

/-- The compact Gram, LLL and tidy allowances use the same linear word scale. -/
theorem shortKernelRoom {m d e} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (w : Window) (fit : (shortBudget₂ child D).fits w) (degree : e+17 ≤ 256) :
    Kern4.kernelWords m d ((m+d+2)^e*(width D+2)) ≤ (w.env 0).width := by
  have hx : 8 ≤ m+d+2 := by have := ad.columns_le_rows; omega
  apply shortKernelWordsAt (k := 8) (e := e+1) D fit le_rfl (extraTwo hx (by omega : 0<width D+2) le_rfl)
  · exact (by decide : 8388608 ≤ 8^8).trans (Nat.pow_le_pow_left hx 8)
  · omega

theorem shortBlockPower {m d x e} (B : Mat m d) (rank : FullColRank B) (hx : 8 ≤ x) (he : 1 ≤ e)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) (i r : ℕ) (inside : i+r ≤ d) :
    width (C5.block B i r) ≤ x^(e+8) := by
  have grow (j : ℕ) (hj : 1 ≤ j) : x ≤ x^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<x) hj
  have c := short_block_common B rank ((Common.input B).mono wb) hx hm hd (grow e he) i r inside
  have eq : x^4*x^e=x^(e+4) := by rw [←pow_add,Nat.add_comm 4 e]
  rw [eq] at c
  simpa only [←pow_add,show 4+(e+4)=e+8 by omega] using (short_common_width c hx hm (by omega) (grow (e+4) (by omega)))

theorem shortSubPower {m d x e} (o : Oracle) (B : Mat m d) (rank : FullColRank B) (pos : 0<d)
    (ex : ExactUpTo o d) (hx : 2 ≤ x) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) (side : Bool) :
    width (intMatrixRat (SlideMove.subRun o B side).out) ≤ x^(e+60) := by
  let r := SlideMove.subRun o B side
  have reduced (Z : Change d) : SizeReduced (applyChange B (C5.tidy B Z).out) := by
    rw [C5.tidy_out,C5.change_combine]
    exact reduceSuffix_sizeReduced _ 0 (by intros; omega)
  have red : SizeReduced (applyChange B r.out) := by
    cases side with
    | true => change SizeReduced (applyChange B (C5.dualMove o B).out); rw [SlideDualMove.model]; exact reduced _
    | false =>
      change SizeReduced (applyChange B (C5.primal o B).out)
      rw [show (C5.primal o B).out=(C5.install B (o B).out).out from by simp only [C5.primal,Bind.bind,C5.query],C5.install_out]
      exact reduced _
  have gs := C5.move_local_gs o B rank pos le_rfl ex (C5.input_columns B _ le_rfl) side
  have mag := C5.reduced_columns (applyChange B r.out) red (2*width B+d) gs
  have bound : 2*width B+d+d+1 ≤ x^(e+12) := by c5_matrix_bound hx
  simpa only [Nat.max_eq_right (show e ≤ e+12 by omega),Nat.add_assoc] using
    (change_power hx B rank r.out hm hd wb (C5.columnBound_mono mag bound)).2

theorem shortWorkspaceLimits {p N top i j r : ℕ} (room : p+100*(N+2)^2 ≤ top)
    (hi : i≤N) (hj : j≤N) (hr : r≤N) :
    LLL.limit p i j < top ∧ LLL.limit p j j < top ∧ LLL.limit p i r < top ∧ SlideBlock.limit p i j r < top := by
  obtain ⟨lll,block⟩ := ShortPage.move_limits p hi hj hr
  exact ⟨lll.trans_le room,(ShortPage.move_limits p hj hj hj).1.trans_le room,
    (ShortPage.move_limits p hi hr hj).1.trans_le room,block.trans_le room⟩

theorem shortCursorRoom {m d r} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (past : List Query) (dual : Bool) (rd : r ≤ d) (w : Window)
    (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    ∀ rm : SlideArena.OneRoom l past r, let p := queryBase l past r dual rm
      p+96+112*(m+d+2)^2 ≤ w.hi ∧ (SlideArena.moveLayout l past r dual rm).work ≤ p := by
  intro l rm p
  have off := queryBase_le (N := m+d) l past r dual rm (by omega) (by omega) (by omega)
  have cap := (short_layout_room D child high ad).trans ((shortBudget₂_covers child D).fits fit).1
  change l.work+672+100*(m+d+2)^2+64*2^(half d)*(m+d+2)^2 ≤ w.hi at cap
  have k : 2 ≤ half d := by unfold half; omega
  have pad := Nat.mul_le_mul_right ((m+d+2)^2) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide : 0<2) k))
  have square := Nat.pow_le_pow_left (show 2 ≤ m+d+2 by omega) 2
  exact ⟨by dsimp only [p]; omega,ShortPage.move_offset l past r dual rm⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
