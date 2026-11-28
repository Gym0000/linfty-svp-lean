import LinftySVP.Layered.Enumeration.Impl.Amplify.State
import LinftySVP.Layered.Enumeration.Impl.Amplify.Model

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main
open Main.Impl.Basic
open scoped Classical

def body (s : Image) : Text :=
  .seq (s.invoke .round (by decide) s.basicText)
    (.seq (s.invoke .roundUpdate (by decide) s.candidateText) (s.part .roundNext))

/-- One charged physical round, including both calls and restoration of the
saved register 4. The count prelude and outer loop are proved separately. -/
structure Remaining : Prop where
  step : ∀ (s : Image), amplifyCode.Installed s → ResourceBounds s.prices s.base →
    s.CallAt .round → s.CallAt .roundUpdate →
    ∀ (a : Input) (w : Window),
      available s.prices s.base.image.reduction a w .amplify →
    ∀ L, s.limit ≤ L → ∀ (F : HProp) (left : ℕ), left+1 ≤ a.n + 1 →
    ∀ m : MinSet a.B,
      USim (s.prices.window a) L (lowered (body s))
        (LoopState s.prices a w F (left+1) m)
        (roundModel s.prices s.base.image.reduction a m)
        (LoopState s.prices a w F left)

private theorem guard_width {s : Image} {a : Input} {w : Window} {F : HProp}
    {left : ℕ} (le : left ≤ a.n + 1) (m : MinSet a.B) :
    ∀ u, LoopState s.prices a w F left m u → bits (u 4) ≤ ((s.prices.window a).env 0).width := by
  intro u h
  rw [h.2]
  exact counter_width le

private theorem while_sim (s : Image) (a : Input) (w : Window) (L : ℕ) (F : HProp)
    (step : ∀ left, left+1 ≤ a.n + 1 → ∀ m : MinSet a.B,
      USim (s.prices.window a) L (lowered (body s))
        (LoopState s.prices a w F (left+1) m)
        (roundModel s.prices s.base.image.reduction a m)
        (LoopState s.prices a w F left)) :
    ∀ left, left ≤ a.n + 1 → ∀ m : MinSet a.B,
      USim (s.prices.window a) L (lowered (.whilePos 4 (body s)))
        (LoopState s.prices a w F left m)
        (loopModel s.prices s.base.image.reduction a left m)
        (LoopState s.prices a w F 0) := by
  let W := s.prices.window a
  have bank : ctl < W.hi := bankFits
  intro left
  induction left with
  | zero =>
    intro le m
    have off (u : Memory) (h : LoopState s.prices a w F 0 m u) : ¬ 0 < u 4 := by
      rw [h.2]
      decide
    have run := USim.whileDone (w := W) (L := L) (r := (4 : Fin 256)) (body := body s)
      m off bank (guard_width le m)
    refine USim.imp run (fun _ h => h) ?_
    intro y z _ h
    obtain ⟨heq,u,hu,eu⟩ := h
    exact eu.symm ▸ (heq.symm ▸ hu.control)
  | succ left ih =>
    intro le m
    have pos (u : Memory) (h : LoopState s.prices a w F (left+1) m u) : 0 < u 4 := by
      rw [h.2]
      positivity
    refine USim.whileMore (r := (4 : Fin 256)) pos bank (guard_width le m)
      (step left le m) (fun _ _ _ h h' => h.unique h') ?_
    intro y _
    exact (ih (by omega) y).imp
      (fun _ h => by
        obtain ⟨u,hu,eq⟩ := h
        exact eq.symm ▸ hu.control) (fun _ _ _ h => h)

private theorem amplify_sim (remaining : Remaining) (s : Image)
    (installed : amplifyCode.Installed s) (paid : Covers s.prices amplifyNeed)
    (resources : ResourceBounds s.prices s.base) (round : s.CallAt .round)
    (keep : s.CallAt .roundUpdate) (a : Input) (w : Window)
    (ok : available s.prices s.base.image.reduction a w .amplify) :
    PortSimulation s a s.amplifyText (port s.prices s.base.image.reduction a w .amplify) := by
  intro L hl x F
  let p := s.prices
  let r := s.base.image.reduction
  let head := start_sim p a w ok.1 L F
  let loop := while_sim s a w L F (remaining.step s installed resources round keep a w ok L hl F)
  have run := USim.bind head (fun _ _ _ h h' => h.unique h') (fun m _ =>
    USim.bind (loop (a.n + 1) le_rfl m) (fun _ _ _ h h' => h.unique h')
      (fun out _ => finish_sim p a w ok.1 resources.valid L F out))
  change USim (p.window a) L
    (.seq (lowered (.seq countText (s.part .roundsStart)))
      (.seq (lowered (.whilePos 4 (body s))) (lowered (s.part .roundsEnd)))) _ _ _
  rw [installed.1,installed.2.2.1]
  exact USim.budget run (amplifyModel_value p r a) (amplifyModel_ops p r a paid)

def amplifyExportOfRound (remaining : Remaining) : AmplifyExport where
  code := amplifyCode
  need := amplifyNeed
  row s installed paid resources round keep := by
    apply rowOfSimulation s .amplifyCollect
    · intro a w req
      cases req
      rfl
    · intro a w req
      cases req
      exact fun _ _ h => result_decode h
    · intro a w req ok
      cases req
      exact amplify_sim remaining s installed paid resources round keep a w ok

end LinftySVP.Layered.Enumeration.Impl.Amplify
