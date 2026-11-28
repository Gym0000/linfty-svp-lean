import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Update
import LinftySVP.Layered.Impl.Grid.Link

/-! Fragment equivalence is a congruence for the structured constructors. -/

namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
abbrev TEquiv := Main.Impl.Grid.Link.Equiv

theorem equiv_seq {a b c d : Text} (h₁ : TEquiv a b) (h₂ : TEquiv c d) : TEquiv (.seq a c) (.seq b d) := by
  intro pc
  simp only [TEquiv, Main.Impl.Grid.Link.Equiv] at *
  simp only [Main.Impl.Grid.Link.fragment_seq, h₁ pc, Main.Impl.Grid.Link.Equiv.size h₁, h₂ (pc+(lowered b).size)]

theorem equiv_ifPos {a b z : Text} (r : Fin 256) (h : TEquiv a b) :
    TEquiv (.ifPos r a z) (.ifPos r b z) := by
  intro pc
  have hs := h.size
  have hf : ∀ pc, fragment ctl (lowered a) pc = fragment ctl (lowered b) pc := h
  show fragment ctl (lowered (.ifPos r a z)) pc = fragment ctl (lowered (.ifPos r b z)) pc
  simp only [lowered, Named.Stmt.lower] at hf hs ⊢
  simp [fragment, locations] at hf ⊢
  exact ⟨by rw [hs], hf _⟩

/-- An auxiliary legacy image carrying the five legacy terminal parts and the
legacy site wrappers. The stash transfer is folded into its `enter .reportUpdate`.
Its texts are fragment-equivalent to the installed V2 texts. -/
def auxImage (s : Image) : Main.Image where
  reduction := s.base.image.reduction
  cutoff := s.base.image.cutoff
  smallSolver := s.base.image.smallSolver
  part
    | .terminalStart => Main.Impl.Terminal.terminalStart
    | .terminalQuery => Main.Impl.Terminal.terminalQuery
    | .terminalReport => Main.Impl.Terminal.terminalReport
    | .terminalNext => Main.Impl.Terminal.terminalNext
    | .terminalEnd => Main.Impl.Terminal.terminalEnd
    | .candidate => s.candidateText
    | k => s.base.image.part k
  prepare
    | .reportBudget => Main.Impl.Terminal.prepareReportBudget
    | .reportUpdate => Main.Impl.Terminal.prepareReportUpdate
    | k => s.base.image.prepare k
  receive
    | .reportBudget => Main.Impl.Terminal.receiveReportBudget
    | .reportUpdate => Main.Impl.Terminal.receiveReportUpdate
    | k => s.base.image.receive k
  enter
    | .reportUpdate => .seq (.seq fetchStash (.seq (appendHandle 7) .skip))
        (Main.Impl.Adapters.enter Main.Site.round)
    | k => s.base.image.enter k
  leave
    | .reportUpdate => Main.Impl.Adapters.leave Main.Site.round
    | k => s.base.image.leave k

theorem auxImage_installed (s : Image) : Main.Impl.Terminal.Installed (auxImage s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem invoke_equiv (s : Image) :
    TEquiv ((auxImage s).invoke .reportUpdate ((auxImage s).part .candidate)) (updateInvoke s) := by
  intro pc
  simp only [Main.Image.invoke, Main.Image.call, updateInvoke, Image.call, prepareUpdate, receiveUpdate, Main.Impl.Terminal.Machine.seqs,
    List.foldr_cons, List.foldr_nil, auxImage, Site.flagSite,
    Main.Impl.Grid.Link.fragment_seq, Main.Impl.Grid.Link.size_seq,
    Main.Impl.Grid.Link.fragment_skip, Main.Impl.Grid.Link.size_skip,
    List.append_nil, List.append_assoc, Nat.add_assoc, Nat.add_zero]

theorem livePart_equiv (s : Image) :
    TEquiv (Main.Impl.Terminal.Termination.livePart (auxImage s)) (livePart s) := by
  unfold Main.Impl.Terminal.Termination.livePart livePart Main.Image.whenLive
  refine equiv_ifPos 3 (equiv_seq (fun _ => rfl) (equiv_ifPos 3 (invoke_equiv s)))

theorem steps_livePart {s : Image} {w : Window} {m u : Memory} {k : ℕ}
    (h : Steps w (Main.Impl.Terminal.Termination.livePart (auxImage s)) m u k) :
    Steps w (livePart s) m u k :=
  Main.Impl.Grid.Link.steps (livePart_equiv s) h

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
