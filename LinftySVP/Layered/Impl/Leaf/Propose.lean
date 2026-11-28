import LinftySVP.Layered.Impl.Leaf.Transform
import LinftySVP.Layered.Impl.Leaf.Stage

/-! A complete leaf proposal and the saved arguments for its checked call. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Propose

open Algorithm Structured Model Kit Workspace LoopState

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def code : Text := .seq Transform.code Stage.code
def bound (d : GridData a.n) := Transform.bound d+Stage.cost

def post (x : View a w d c) (j : ℕ) (xs : List (Vec a.n)) (m v : Memory) : Prop :=
  Stage.Ready x j xs v ∧ SameOutside (footprint w) m v ∧
    Selection.result x.geom.proposal (Selection.decode (n := a.n) x.geom.proposal v) v ∧
    ∀ y, Selection.decode (n := a.n) x.geom.proposal v = .ok (some y) →
      ∀ z ∈ wordsV y, bits z ≤ (w.env 0).width

private def stageOne (x : View a w d c) {j : ℕ} {xs : List (Vec a.n)} {m u : Memory}
    (entry : Transform.post x j xs m u) (hi : j ≤ Lcap a.n) :
    Prime.Execution w Stage.code u Stage.cost (PMF.pure (Selection.decode (n := a.n) x.geom.proposal u))
      (Selection.decode (n := a.n) x.geom.proposal)
      (post x j xs m) := by
  let step := Stage.path x entry.1 hi
  let v := step.choose
  have h := step.choose_spec
  let out := Selection.decode (n := a.n) x.geom.proposal u
  have same : Selection.result x.geom.proposal out v := by
    have tag := h.2.2.2.2.1
    have flag := h.2.2.2.1
    have data := entry.2.2.1
    dsimp only [out]
    generalize e : Selection.decode (n := a.n) x.geom.proposal u = choice at data ⊢
    cases choice with
    | error z => exact ⟨data.1,flag.trans data.2.1,tag.trans data.2.2⟩
    | ok o =>
      cases o with
      | none => exact ⟨flag.trans data.1,tag.trans data.2⟩
      | some y =>
        refine ⟨flag.trans data.1,tag.trans data.2.1,?_⟩
        intro i hi
        exact (h.2.2.2.2.2 _ (by rw [x.proposal_def]; omega)).trans (data.2.2 i hi)
  have decode := Selection.read_result same
  refine Prime.Execution.deterministic h.1 _ _
    ⟨h.2.2.1,entry.2.1.trans h.2.1,?_,fun y eq => entry.2.2.2 y (decode.symm.trans eq)⟩
    out decode
  change Selection.result _ (Selection.decode (n := a.n) _ v) v
  rw [decode]
  exact same

def execute (x : View a w d c) {r : Reduction} {j : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (ready : Live x j xs m) (width : SamplerCache.Widths a d)
    (node : NodeAt r a d 0 c) (words : x.req.widthOK) (cap : j ≤ Lcap a.n) :
    Prime.Execution w code m (bound d) (decision a.S d c).value
      (Selection.decode (n := a.n) x.geom.proposal) (post x j xs m) := by
  let draw := Transform.execute x ready width node words
  let last := draw.seq (g := fun ans => PMF.pure ans) (fun u h => stageOne x h cap)
  simpa only [code,bound,PMF.bind_pure] using last

end LinftySVP.Layered.Main.Impl.Leaf.Propose
