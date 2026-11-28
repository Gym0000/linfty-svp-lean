import LinftySVP.Layered.Impl.Basic.Run

/-! C12 `Basic`: the loop over the scale grid. The certificate is the
canonical execution selected by a termination witness of the frozen basic
text. The witness and the refinement at every placement limit come from the
same uniform derivation, which consumes the seven frozen call contracts. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose

/-- Entry memories of the basic port. Neither selector occurs in it. -/
def Entry (a : Input) (w : Window) (m : Memory) : Prop :=
  ∃ _ : Unit, holds (localPre w a (treeDepth a.n+20) (seeded a)) m

/-- Every entry of the frozen basic text returns within one common fuel. -/
def Terminates (s : Image) : Prop :=
  ∀ (a : Input) (w : Window), ∃ K, Halts Main.ctl (lowered s.basicText) (Entry a w) K

/-- The caller-owned code of the image: its deterministic paths at every sized
entry, and charges covered by the model's reservation per scale. -/
structure Fragments (s : Image) (k : Input → Charges) : Prop where
  paths : ∀ (a : Input) (w : Window), sized w a (treeDepth a.n+20) (seeded a) →
    Paths s a w (kid a w) (k a)
  budget : ∀ a : Input,
    (k a).start+(k a).finish+(k a).next+(k a).costs.total+18 ≤ packetGlue a.n a.S

theorem available_basic (s : Image) (r : Reduction) (a : Input) (w : Window) :
    s.available r (.basic : Request a .basic) w :=
  ⟨⟨trivial,trivial,fun _ hz => seeded_bits a hz⟩,by intro e; cases e⟩

/-- The row of the certificate table: the canonical execution of the witness. -/
def certificate (s : Image) (t : Terminates s) : Kit.SlotCert s .basic :=
  fun _ _ a w q _ => match q with
    | .basic => ⟨canon (t a w).choose_spec,(t a w).choose,fun _ _ => le_rfl⟩

section Calls
variable (s : Image) {k : Input → Charges} (frag : Fragments s k) (r : Reduction)
  (sm : SmallSolution s.cutoff.value) (gw : GammaWordsBound) (rw : ReducedWordsBound r)
  (nw : NodeWordsBound r) (lw : ListWordsBound r) (c₁ : s.CallAt r sm .prime)
  (c₂ : s.CallAt r sm .gamma) (c₃ : s.CallAt r sm .preprocess) (c₄ : s.CallAt r sm .root)
  (c₅ : s.CallAt r sm .firstTree) (c₆ : s.CallAt r sm .secondTree)
  (c₇ : s.CallAt r sm .terminal)
include frag gw rw nw lw c₁ c₂ c₃ c₄ c₅ c₆ c₇

theorem context (a : Input) (w : Window) (fit : sized w a (treeDepth a.n+20) (seeded a))
    (L : ℕ) (hl : s.limit ≤ L) : Ctx s r sm a w (k a) L :=
  ⟨available_basic s r a w,fit,hl,frag.paths a w fit,gw,rw,nw,lw,c₁,c₂,c₃,c₄,c₅,c₆,c₇⟩

/-- The witness, from the call contracts of any one pair of selectors. -/
theorem terminates : Terminates s := by
  intro a w
  by_cases fit : sized w a (treeDepth a.n+20) (seeded a)
  · have x := context s frag r sm gw rw nw lw c₁ c₂ c₃ c₄ c₅ c₆ c₇ a w fit s.limit le_rfl
    obtain ⟨B,h⟩ := run_usim x emp (frag.budget a)
    refine ⟨B,fun st hs live => ?_⟩
    obtain ⟨_,hs⟩ := hs
    exact (h st (by rw [sep_emp]; exact hs) live).2
  · refine ⟨0,fun st hs _ => ?_⟩
    obtain ⟨_,d,hd⟩ := hs
    exact (fit hd.1).elim

/-- The local contract of the basic row: the canonical execution refines the
model at every placement limit. Callers that assemble the call contract of
`.round` before the final table exists use this with `callAt_of_row`. -/
theorem codeRefines (t : Terminates s) :
    Kit.CodeRefines (s := s) (i := .basic) (t := s.basicText) (certificate s t) r sm := by
  intro a w q hc L hl
  cases q
  change Refines (canon (t a w).choose_spec) (fun _ : Unit => localPre w a (treeDepth a.n+20) (seeded a))
    (candidateRep w a) (readCandidate w a) (fun _ => mapC BasicResult.best (basic r a.B a.valid))
    (w.unit L) L (w.env L)
  apply Sim.toRefines
  · intro _ mem hm
    exact ⟨(),hm⟩
  · intro b mem hm
    exact Adapters.readCandidate_of_packet a w mem b (packet_unique w _ mem hm)
  · intro _ st F hs live
    have fit : sized w a (treeDepth a.n+20) (seeded a) := by
      obtain ⟨d,hd⟩ := holds_left hs
      exact hd.1
    have x := context s frag r sm gw rw nw lw c₁ c₂ c₃ c₄ c₅ c₆ c₇ a w fit L hl
    obtain ⟨B,h⟩ := run_usim x F (frag.budget a)
    exact (h st hs live).1

end Calls

end LinftySVP.Layered.Main.Impl.Basic
