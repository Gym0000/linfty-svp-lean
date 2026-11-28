import LinftySVP.Layered.Impl.Terminal.Component
import LinftySVP.Layered.Impl.Adapters
import LinftySVP.Layered.Impl.Guard
import LinftySVP.Layered.Impl.Candidate

/-! Instantiate the two frozen child calls using their concrete owners,
independently of a terminal or full-image certificate table. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Children
open Algorithm Structured Model Kit

open private Site.taggedReturn from LinftySVP.Layered.Main.Program
open private Guard.certified from LinftySVP.Layered.Impl.Guard

private theorem from_child (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site)
    (ad : s.Adapters r sm site)
    (child : ∀ (a : Input) (c : Window) (q : Request a site.child), s.available r q c → ∀ L,
      Nonempty (Main.Component (s.text site.child) (protocol r sm a c q) c L)) : s.CallAt r sm site := by
  intro a w p q hp hs mode dom words small c saved room L limit
  have fits := (site.layout p q w hs (q.listsFit_of_domain r dom)).2.2.2
  refine ⟨fits,fun x => ?_⟩
  obtain ⟨⟨en⟩,⟨leave⟩⟩ := ad a w p q hp hs mode dom words small saved room L limit fits x
  obtain ⟨sub⟩ := child a c q ⟨⟨site.child_placement q c mode,dom,words⟩,small⟩ L
  let port := protocol r sm a c q
  let frame := parked p w c saved
  let framed := sub.framedInput x frame
  let inner := Main.Component.inParent w p.payload.length (Site.spill p) (page a.n a.S) L framed
  cases test : site.testsTag <;> simp only [leavePort,test] at leave
  · exact ⟨en.thenCall (inner.thenCall leave)⟩
  · let tagged := inner.ensure (TaggedReturn c port x) (fun _ _ hy => Site.taggedReturn test q hy)
    exact ⟨en.thenCall (tagged.thenCall leave)⟩

theorem budget (s : Image) (ad : Adapters.Installed s) (part : s.part .guard = Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) : s.CallAt r sm .reportBudget := by
  apply from_child s r sm .reportBudget (Adapters.adaptersAt s ad r sm .reportBudget)
  intro a c q hc L
  have eqn : s.text Site.reportBudget.child = Guard.code := part
  rw [eqn]
  let guard := Guard.certified s r sm a c q hc
  exact ⟨⟨guard.val,guard.property L⟩⟩

def concreteInvoke (site : Site) (prepare callee receive : Text) : Text :=
  .seq prepare (.seq (.seq (Adapters.enter site) (.seq callee (Adapters.leave site))) receive)

end LinftySVP.Layered.Main.Impl.Terminal.Children
