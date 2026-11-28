import LinftySVP.Layered.Impl.Amplify.Text
import LinftySVP.Layered.Impl.Adapters
import LinftySVP.Layered.Impl.Candidate

/-! A uniform fuel for the update call from the installed adapters and the
installed C2 text: one entry instruction, the C2 update fuel, three exit
instructions. The C2 fuel depends only on the input. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

open private updateFuel from LinftySVP.Layered.Impl.Candidate

def anyReduction : Reduction := ⟨fun A => A,fun _ => 0⟩
def anySmall (N : ℕ) : SmallSolution N := ⟨fun B hb _ => initial B hb,fun _ => 0⟩

theorem candidate_ceiling (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input)
    (w : Window) (b : Candidate a.B) (v : Vec a.n) (hc : s.available r (.update b v) w) :
    (Candidate.localCertificate s r sm a w (.update b v) hc).ceiling = updateFuel a := rfl

def updateCost (a : Input) := 1+(updateFuel a+3)

theorem leave_shape (site : Site) (h : site.testsTag = false) :
    ∃ ops : Ops, Adapters.leave site = .seq (block ops) (.atom (.load 0 4)) ∧ ops.length ≤ 2 := by
  refine ⟨_,rfl,?_⟩
  simp only [h]
  decide

/-- Straight-line exit code stops within three instructions from any live state. -/
theorem leave_stops (site : Site) (h : site.testsTag = false) (t : State) (live : t.halted = false) :
    ∃ law, StopsWithin Main.ctl (lowered (Adapters.leave site)) t law 3 := by
  obtain ⟨ops,e,hl⟩ := leave_shape site h
  rw [e]
  let ca := (blockCert bank 0 ops)
  let cb := Returning.atom Main.ctl ((Named.Op.load (0 : Fin 256) 4).lower bank 0) (fun _ => True)
  let c : Returning Main.ctl (lowered (.seq (block ops) (.atom (.load 0 4)))) (fun _ => True) :=
    Returning.seq ca.val cb (fun _ _ _ _ => trivial) (fun _ => 1) (fun _ _ _ _ => le_rfl)
  exact ⟨_,(StopsWithin.ofReturning c t trivial live).mono (by
    change ca.val.bound t+1 ≤ 3
    have := ca.property t
    omega)⟩

theorem update_fin (s : Image) (cand : s.part .candidate = Candidate.code) (ad : Adapters.Installed s) :
    UpdateFin s updateCost := by
  intro a w b v t G fr inc wv live hs
  let q : Request a .candidate := .update b v
  let P : HProp := q.input (child a w) ∗ parked (amp a) w (child a w) []
  have cap : (child a w).ptr < w.hi := by have := fr.child_room; omega
  let ce := Adapters.enterComponent .roundUpdate w (child a w) P cap s.limit
  have e : lowered (s.call .roundUpdate (s.part .candidate)) = Stmt.seq (lowered (Adapters.enter .roundUpdate))
      (Stmt.seq (lowered Candidate.code) (lowered (Adapters.leave .roundUpdate))) := by
    rw [Image.call,ad.enter_eq,ad.leave_eq,cand]; rfl
  rw [e]
  have entry : (enterPort w (child a w) P).entry t.mem := ⟨(),holds_left hs⟩
  have hla := (StopsWithin.ofReturning ce.certificate.exec t entry live).mono
    (ce.certificate.bounded t entry)
  have ceil : ce.certificate.ceiling = 1 := rfl
  rw [ceil] at hla
  have hc : s.available anyReduction q (child a w) :=
    ⟨⟨trivial,inc,upd_width inc wv⟩,by intro e; cases e⟩
  let cc := Candidate.localCertificate s anyReduction (anySmall _) a (child a w) q hc
  have each : ∀ x ∈ (ce.certificate.exec.law t).support, ∃ lb,
      StopsWithin Main.ctl (Stmt.seq (lowered Candidate.code) (lowered (Adapters.leave .roundUpdate)))
        x.2 lb (updateFuel a+3) := by
    intro x hx
    have post := ce.refines.represents () t G hs x hx
    have live₁ := ce.certificate.exec.running t entry live x hx
    have entry₁ : (protocol anyReduction (anySmall s.cutoff.value) a (child a w) q).entry x.2.mem :=
      ⟨(),holds_left (holds_left post)⟩
    have hcand := (StopsWithin.ofReturning cc.exec x.2 entry₁ live₁).mono (cc.bounded x.2 entry₁)
    rw [candidate_ceiling] at hcand
    have each₂ : ∀ y ∈ (cc.exec.law x.2).support, ∃ lc,
        StopsWithin Main.ctl (lowered (Adapters.leave .roundUpdate)) y.2 lc 3 :=
      fun y hy => leave_stops .roundUpdate rfl y.2 (cc.exec.running x.2 entry₁ live₁ y hy)
    classical
    let next : ℕ × State → PMF (ℕ × State) := fun y =>
      if hy : y ∈ (cc.exec.law x.2).support then (each₂ y hy).choose else PMF.pure y
    exact ⟨_,StopsWithin.seqTight hcand next (fun y hy => by
      simp only [next,dite_eq_left hy]; exact (each₂ y hy).choose_spec)⟩
  classical
  let next : ℕ × State → PMF (ℕ × State) := fun x =>
    if hx : x ∈ (ce.certificate.exec.law t).support then (each x hx).choose else PMF.pure x
  exact ⟨_,StopsWithin.seqTight hla next (fun x hx => by
    simp only [next,dite_eq_left hx]; exact (each x hx).choose_spec)⟩

end LinftySVP.Layered.Main.Impl.Amplify
