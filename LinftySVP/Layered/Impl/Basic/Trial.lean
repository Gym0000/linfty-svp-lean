import LinftySVP.Layered.Impl.Basic.Context

/-! One trial of the loop body: seven wrapped calls from the frozen call
contracts, the caller-owned paths and the live tests between them. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

variable {s : Image} {r : Reduction} {sm : SmallSolution s.cutoff.value} {a : Input} {w : Window}
  {k : Charges} {L : ℕ}

/-- The trial is over and the incumbent `b` is in the spill page. -/
def Done (a : Input) (w : Window) (F : HProp) (rem : ℕ) (b : Candidate a.B) (u : Memory) : Prop :=
  incumbent a b ∧ Owns w F u ∧
    ∃ log, log.length ≤ logCap a ∧ Home a w (kid a w) rem (wordsV b.val) log u

theorem Home.ctl {c : Window} {rem : ℕ} {bw log : List ℤ} {v : Memory}
    (h : Home a w c rem bw log v) : Home a w c rem bw log (v.update Main.ctl 1) := by
  have above := w.above
  have ctl : Main.ctl = 256 := rfl
  have keep : ∀ i, i ≠ 256 → (v.update Main.ctl 1) i = v i := fun i hi => by
    simp [Finsupp.update_apply,ctl,hi]
  refine ⟨(keep 0 (by decide)).trans h.base,(keep 1 (by decide)).trans h.brk,
    (keep 2 (by decide)).trans h.top,?_,?_⟩
  · intro i hi
    rw [keep _ (by omega)]
    exact h.parent i hi
  · intro i hi
    rw [keep _ (by omega)]
    exact h.saved i hi

theorem Owns.ctl {F : HProp} {v : Memory} (h : Owns w F v) : Owns w F (v.update Main.ctl 1) :=
  h.step ((SameOutside.refl _ v).update (by
    change (256 : ℕ) ∈ Finset.range 258 ∪ Finset.Ico w.ptr w.hi
    simp) 1)

theorem Done.ctl {F : HProp} {rem : ℕ} {b : Candidate a.B} {v : Memory} (h : Done a w F rem b v) :
    Done a w F rem b (v.update Main.ctl 1) := by
  obtain ⟨inc,own,log,cap,home⟩ := h
  exact ⟨inc,own.ctl,log,cap,home.ctl⟩

theorem answer_ret {α : Type} (a : Input) {enc : α → List ℤ} (v : Answer α)
    (okWords : ∀ x, v = .ok x → ∀ z ∈ enc x, bits z ≤ payloadBits a) :
    answerWords enc v ≠ [] ∧ ∀ z ∈ answerWords enc v, bits z ≤ payloadBits a := by
  cases v with
  | ok x =>
    refine ⟨by simp [answerWords],fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | h
    · exact zero_bits a
    · exact okWords x rfl z h
  | error e =>
    refine ⟨by simp [answerWords],fun z hz => ?_⟩
    obtain rfl := List.mem_singleton.mp hz
    exact tag_bits a e

/-- A tagged site of the trial with its live test: the wrapped call, then
either the rest of the trial or the unchanged incumbent. -/
theorem tagged_stage {α : Type} (x : Ctx s r sm a w k L) (F : HProp) {site : Site}
    (mine : site.parent = .basic) (keep : ∀ bw y, siteBest site bw y = bw)
    (noTerm : site ≠ .terminal) {next : Text} {lv rem : ℕ} (pos : 0 < rem)
    (le : rem ≤ (grid a).length) {best : Candidate a.B} (inc : incumbent a best)
    {log ys : List ℤ} {M : Comp (Answer α)} {enc : α → List ℤ} {dec : Memory → List ℤ}
    (hys : sitePayload a site (wordsQ (scaleOf a rem)) log (wordsV best.val) = ys)
    (comp : Component (s.call site (s.text site.child)) ⟨Unit,List ℤ,
        fun _ => staged w (kid a w) (localPre (kid a w) a lv ys ∗ Parked w (kid a w) (seeded a)
          (savedWords a w (kid a w) rem (wordsV best.val) log)),
        fun y => resumed site w (kid a w) (packet (kid a w) y ∗ Parked w (kid a w) (seeded a)
          (savedWords a w (kid a w) rem (wordsV best.val) log)),
        dec,fun _ => (costed enterOps ()).bind fun _ =>
          (mapC (answerWords enc) M).bind fun y => costed leaveOps y⟩ w L)
    (sz : sized (kid a w) a lv ys) (shape : LogShape a site log)
    (words : ∀ z ∈ ys, bits z ≤ payloadBits a) (cap : log.length ≤ logCap a)
    (failCap : ∀ t : ℤ, (siteLog site log [t]).length ≤ logCap a)
    (okFacts : ∀ v, Except.ok v ∈ M.value.support → (∀ z ∈ enc v, bits z ≤ payloadBits a) ∧
      (siteLog site log (0 :: enc v)).length ≤ logCap a)
    {ok : α → Comp (Candidate a.B)}
    (onOk : ∀ v, Except.ok v ∈ M.value.support → USim w L (lowered next)
      (fun u => Owns w F u ∧
        Home a w (kid a w) rem (wordsV best.val) (siteLog site log (0 :: enc v)) u)
      (ok v) (Done a w F rem)) :
    USim w L (lowered (.seq (s.invoke site (s.text site.child)) (Image.whenLive next)))
      (fun m => Owns w F m ∧ Home a w (kid a w) rem (wordsV best.val) log m)
      (opStage (k.prep site+k.recv site+13) M enc (Comp.pay 0 (Comp.pure best)) ok)
      (Done a w F rem) := by
  have bwLen := wordsV_length best.val
  have ret : ∀ y ∈ (mapC (answerWords enc) M).value.support, y ≠ [] ∧
      (∀ z ∈ y, bits z ≤ payloadBits a) ∧ (site = .terminal → y.length = 1+2*a.n) ∧
      (savedWords a w (kid a w) rem (siteBest site (wordsV best.val) y)
        (siteLog site log y)).length+1 ≤ page a.n a.S ∧ (siteLog site log y).length ≤ logCap a := by
    intro y hy
    rw [value_mapC] at hy
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have facts := answer_ret a (enc := enc) v (fun x e z hz => (okFacts x (e ▸ hv)).1 z hz)
    have post : (siteLog site log (answerWords enc v)).length ≤ logCap a := by
      cases v with
      | ok v => exact (okFacts v hv).2
      | error e => exact failCap _
    refine ⟨facts.1,facts.2,fun h => absurd h noTerm,?_,post⟩
    rw [keep]
    exact fits_of_cap _ _ _ bwLen post
  refine stage_usim x.reg (site_usim x.paths (kid_geometry a w) mine hys comp sz pos le bwLen shape
    x.wide words (fits_of_cap _ _ _ bwLen cap) cap ret F) (fun y y' u h h' => h.2.unique h'.2)
    (fun y u h => h.2.flag) (fun b v h => h.ctl) ?_ ?_
  · intro e _ u hl
    have home := hl.2.home
    rw [keep] at home
    exact ⟨inc,hl.1,siteLog site log (answerWords enc (.error e)),failCap _,home⟩
  · intro v hv
    refine (onOk v hv).imp ?_ (fun _ _ _ h => h)
    intro u hl
    have home := hl.2.home
    rw [keep] at home
    exact ⟨hl.1,home⟩

end LinftySVP.Layered.Main.Impl.Basic
