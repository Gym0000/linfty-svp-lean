import LinftySVP.Layered.Impl.Build.Tree

/-! Assemble the unconditional stopping witness from the start and a ranked single iteration.
The model proof can then select the same execution at all placement limits. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose

structure Iterations (s : Image) (w : Window) (p : Protocol) where
  invariant : Memory → Prop
  rank : Memory → ℕ
  count : ℕ
  startBound : ℕ
  bodyBound : ℕ
  start : ∀ m, p.entry m → ∃ u k, Steps w (s.part .treeStart) m u k ∧ k ≤ startBound ∧
    invariant u ∧ rank u ≤ count
  guard : ∀ m, invariant m → (0 < m 4 ↔ 0 < rank m)
  iteration : ∀ t : State, invariant t.mem → 0 < t.mem 4 → t.halted = false →
    ∃ law, StopsWithin Main.ctl (lowered (body s)) t law bodyBound ∧
      ∀ z ∈ law.support, invariant (z.2.mem.update Main.ctl 1) ∧
        rank (z.2.mem.update Main.ctl 1) < rank t.mem

private theorem step_stops {w : Window} {t : Text} {u : Memory} {k : ℕ} (s : State)
    (path : Steps w t s.mem u k) (live : s.halted = false) :
    ∃ law, StopsWithin Main.ctl (lowered t) s law k ∧ ∀ z ∈ law.support, z.2.mem = u := by
  obtain ⟨v,mem,pc,hl,span⟩ := path s rfl
  refine ⟨PMF.pure (k,v),⟨live,?_,?_,?_,?_⟩,?_⟩
  · rintro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact le_rfl
  · rintro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact pc
  · rintro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact hl live
  · intro P fuel placed enough
    rw [show fuel = k+(fuel-k) from (Nat.add_sub_of_le enough).symm,run_add,
      (span P live placed _ le_rfl).run,PMF.pure_bind,PMF.pure_bind,Nat.add_sub_cancel_left]
  · rintro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact mem

namespace Iterations
variable {s : Image} {p : Protocol} {w : Window} (h : Iterations s w p)

private theorem start_returns (t : State) (he : p.entry t.mem) (hl : t.halted = false) :
    ∃ law, StopsWithin Main.ctl (lowered (s.part .treeStart)) t law h.startBound ∧
      ∀ z ∈ law.support, h.invariant z.2.mem ∧ h.rank z.2.mem ≤ h.count := by
  obtain ⟨u,k,path,paid,inv,small⟩ := h.start t.mem he
  obtain ⟨law,hs,states⟩ := step_stops t path hl
  exact ⟨law,hs.mono paid,fun z hz => (states z hz) ▸ ⟨inv,small⟩⟩

def ceiling := h.startBound+h.count*(h.bodyBound+3)+3

theorem halts (endCode : s.part .treeEnd = .skip) :
    Halts Main.ctl (lowered s.buildText) p.entry h.ceiling := by
  let st : Halts Main.ctl (lowered (s.part .treeStart)) p.entry h.startBound :=
    fun t he hl => let ex := h.start_returns t he hl; ⟨ex.choose,ex.choose_spec.1⟩
  let go : Halts Main.ctl (lowered (body s)) (fun m => h.invariant m ∧ 0 < m 4) h.bodyBound :=
    fun t ⟨hi,hg⟩ hl => let ex := h.iteration t hi hg hl; ⟨ex.choose,ex.choose_spec.1⟩
  have afterStart (t : State) (he : p.entry t.mem) (z) (hz : z ∈ ((canon st).law t).support) :
      h.invariant z.2.mem ∧ h.rank z.2.mem ≤ h.count := by
    obtain ⟨law,hs,post⟩ := h.start_returns (revive t) he rfl
    rw [canon_law st t he ⟨_,hs⟩] at hz
    exact post z hz
  have afterStep (t : State) (hi : h.invariant t.mem) (hg : 0 < t.mem 4)
      (z) (hz : z ∈ ((canon go).law (Returning.loopTest 4 t)).support) :
      h.invariant (Returning.loopReturn Main.ctl t z.2).mem ∧
        h.rank (Returning.loopReturn Main.ctl t z.2).mem < h.rank t.mem := by
    let v := Returning.loopTest 4 t
    obtain ⟨law,hs,post⟩ := h.iteration v hi hg rfl
    change z ∈ ((canon go).law v).support at hz
    rw [canon_law go v ⟨hi,hg⟩ (law := law) (by rw [revive_of_live rfl]; exact ⟨_,hs⟩)] at hz
    exact post z hz
  let loop := Returning.whileOn (condition := 4) (canon go) h.rank h.bodyBound h.guard
    (fun t hi hg z hz => (afterStep t hi hg z hz).1)
    (fun t hi hg z hz => (afterStep t hi hg z hz).2) (by intros; exact le_rfl) h.count
  let tail := Returning.seq loop (Returning.skip Main.ctl) (by intros; trivial) (fun _ => 0) (by intros; exact le_rfl)
  let all := Returning.seq (canon st) tail afterStart (fun _ => h.count*(h.bodyBound+3)+3) (by intros; exact le_rfl)
  rw [buildText_eq,endCode]
  apply Halts.ofReturning all
  intro t _
  change h.startBound+(h.count*(h.bodyBound+3)+3) ≤ h.ceiling
  unfold ceiling; omega

def certificate (endCode : s.part .treeEnd = .skip) : Certificate s.buildText p where
  exec := canon (h.halts endCode)
  ceiling := h.ceiling
  bounded _ _ := le_rfl
end Iterations

end LinftySVP.Layered.Main.Impl.Build
