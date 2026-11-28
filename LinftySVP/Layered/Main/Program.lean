import LinftySVP.Layered.Main.Interface

/-! Static call sites of Algorithms 1 and 2. All marshalling, saving of the
caller, arena movement, counter changes and error exits are instruction text.
The DFS has one loop in the image, independent of the mathematical depth. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured Model
open scoped Classical

/-- Each call site has input and return adapters. A callee can use the whole
register bank. Its caller must park live values outside the callee's window. -/
inductive Site
  | reduction | smallSolver | leafLimit | mergeBudget | mergeLimit | reportBudget | reportUpdate
  | offset | leaf | merge | prime | gamma | preprocess | root | firstTree | secondTree | terminal
  | round | roundUpdate | largeSolver

inductive Part
  | parse | parameters | candidate | prime | gamma | grid | guard | write | reduceBasis | exactSmall
  | checkBasis | checkRadius
  | leafStart | leafPropose | leafNext | leafEnd
  | mergeStart | mergeQuery | mergeTest | mergeNext | mergeEnd
  | treeStart | treeAction | treeNext | treeEnd
  | terminalStart | terminalQuery | terminalReport | terminalNext | terminalEnd
  | scalesStart | scaleNext | scalesEnd | roundsStart | roundNext | roundsEnd

def Site.parent : Site → Id
  | .reduction => .preprocess | .smallSolver | .largeSolver => .dispatch
  | .leafLimit => .leaf | .mergeBudget | .mergeLimit => .merge
  | .reportBudget | .reportUpdate => .terminal
  | .offset | .leaf | .merge => .build
  | .round | .roundUpdate => .amplify
  | _ => .basic

def Site.child : Site → Id
  | .reduction => .reduceBasis | .smallSolver => .exactSmall | .largeSolver => .amplify
  | .leafLimit | .mergeBudget | .mergeLimit | .reportBudget => .guard
  | .reportUpdate | .roundUpdate => .candidate
  | .offset | .root => .grid | .leaf => .leaf | .merge => .merge
  | .prime => .prime | .gamma => .gamma | .preprocess => .preprocess
  | .firstTree | .secondTree => .build | .terminal => .terminal | .round => .basic

def Site.mode {a : Input} : (site : Site) → Request a site.child → Prop
  | .leafLimit, .listCheck _ | .mergeLimit, .listCheck _ => True
  | .mergeBudget, .workCheck .. | .reportBudget, .workCheck .. => True
  | .reportUpdate, .update .. | .roundUpdate, .update .. => True
  | .offset, .shift _ | .root, .root .. => True
  | .leafLimit, _ | .mergeLimit, _ | .mergeBudget, _ | .reportBudget, _ |
    .reportUpdate, _ | .roundUpdate, _ | .offset, _ | .root, _ => False
  | _, _ => True

theorem Site.child_placement {a : Input} (site : Site) (q : Request a site.child) (w : Window)
    (mode : site.mode q) : q.placement w := by
  cases site <;> cases q <;> trivial

def Site.spill {a : Input} {i} : Request a i → ℕ
  | .build _ k _ => k.val+1
  | _ => 1

theorem Site.levels {a : Input} (site : Site) (p : Request a site.parent) (q : Request a site.child) :
    q.levels + Site.spill p + 1 ≤ p.levels := by
  cases site <;> cases p <;> cases q <;> simp only [Request.levels,Site.spill] <;> omega

private theorem Window.within_offset (w : Window) (len spill stride : ℕ) :
    w.ptr+len+1+spill*stride ≤ (w.atOffset len spill stride).ptr ∧
    (w.atOffset len spill stride).hi ≤ w.hi ∧ (w.atOffset len spill stride).width = w.width :=
  ⟨le_rfl,le_rfl,rfl⟩

theorem Site.layout {a : Input} (site : Site) (p : Request a site.parent) (q : Request a site.child)
    (w : Window) (hs : sized w a p.levels p.payload) (ls : q.listsFit) :
    let c := childWindow p w (Site.spill p)
    w.ptr+p.payload.length+1+Site.spill p*page a.n a.S ≤ c.ptr ∧ c.hi ≤ w.hi ∧
      c.width = w.width ∧ sized c a q.levels q.payload :=
  let bounds := w.within_offset p.payload.length (Site.spill p) (page a.n a.S)
  ⟨bounds.1,bounds.2.1,bounds.2.2,nested_sized p q w hs ls _ (site.levels p q)⟩

/-- The cutoff is stored in a fixed constant instruction. The predicate only
checks its syntax, so reading the literal never inspects a probability law. -/
abbrev CutoffLiteral := {op : Named.Op (Fin 256) // ∃ N : ℕ, op = .const 6 (N : ℤ)}

def CutoffLiteral.value (op : CutoffLiteral) : ℕ :=
  match op.val with | .const _ z => z.toNat | _ => 0

def CutoffLiteral.ofNat (N : ℕ) : CutoffLiteral := ⟨.const 6 N,N,rfl⟩
@[simp] theorem CutoffLiteral.value_ofNat (N : ℕ) : (CutoffLiteral.ofNat N).value = N := Int.toNat_natCast N

theorem CutoffLiteral.instruction (op : CutoffLiteral) : op.val = .const 6 op.value := by
  obtain ⟨op,N,rfl⟩ := op
  simp [value]

structure Image where
  reduction : Reduction
  cutoff : CutoffLiteral
  smallSolver : SmallSolution cutoff.value
  part : Part → Text
  prepare : Site → Text
  receive : Site → Text
  enter : Site → Text
  leave : Site → Text

namespace Image
variable (s : Image)

def call (site : Site) (callee : Text) : Text := .seq (s.enter site) (.seq callee (s.leave site))

/-- Caller-owned logic packs the next child and consumes its return in place.
Its live registers and arrays are covered by the parent's loop invariant. -/
def invoke (site : Site) (callee : Text) : Text :=
  .seq (s.prepare site) (.seq (s.call site callee) (s.receive site))

/-- A checked call sets register 3 to a positive value to continue. The
return adapter consumes the signed result tag and restores the caller. -/
def whenLive (next : Text) : Text := .ifPos 3 next .skip
private def loop (start body finish : Text) : Text := .seq start (.seq (.whilePos 4 body) finish)

def leafText : Text := loop (s.part .leafStart)
  (.seq (s.part .leafPropose) (.seq (whenLive (s.invoke .leafLimit (s.part .guard))) (s.part .leafNext)))
  (s.part .leafEnd)

def mergeText : Text := loop (s.part .mergeStart)
  (.seq (s.part .mergeQuery) (.seq (s.invoke .mergeBudget (s.part .guard))
    (.seq (whenLive (.seq (s.part .mergeTest) (whenLive (s.invoke .mergeLimit (s.part .guard)))))
      (s.part .mergeNext)))) (s.part .mergeEnd)

def buildText : Text := loop (s.part .treeStart)
  (.seq (s.part .treeAction) (.seq (.ifPos 5 (s.invoke .leaf s.leafText)
    (.ifPos 6 (s.invoke .offset (s.part .grid)) (s.invoke .merge s.mergeText))) (s.part .treeNext)))
  (s.part .treeEnd)

def terminalText : Text := loop (s.part .terminalStart)
  (.seq (s.part .terminalQuery) (.seq (s.invoke .reportBudget (s.part .guard))
    (.seq (whenLive (.seq (s.part .terminalReport) (whenLive (s.invoke .reportUpdate (s.part .candidate)))))
      (s.part .terminalNext)))) (s.part .terminalEnd)

def preprocessText : Text := .seq (s.part .checkBasis)
  (.seq (whenLive (s.invoke .reduction (s.part .reduceBasis))) (s.part .checkRadius))

def scaleText : Text :=
  let finish := s.invoke .terminal s.terminalText
  let second := .seq (s.invoke .secondTree s.buildText) (whenLive finish)
  let first := .seq (s.invoke .firstTree s.buildText) (whenLive second)
  let root := .seq (s.invoke .root (s.part .grid)) (whenLive first)
  let reduced := .seq (s.invoke .preprocess s.preprocessText) (whenLive root)
  let gamma := .seq (s.invoke .gamma (s.part .gamma)) (whenLive reduced)
  .seq (s.invoke .prime (s.part .prime)) (whenLive gamma)

def basicText : Text := loop (s.part .scalesStart) (.seq s.scaleText (s.part .scaleNext)) (s.part .scalesEnd)
def amplifiedText : Text := loop (s.part .roundsStart) (.seq (s.invoke .round s.basicText)
  (.seq (s.invoke .roundUpdate (s.part .candidate)) (s.part .roundNext))) (s.part .roundsEnd)

/-- The packet starts with its length, then the matrix dimension. The cutoff
is one natural literal fixed before compilation. -/
def dispatchText : Text :=
  .seq (.atom (.const 5 1)) (.seq (.atom (.add 5 0 5)) (.seq (.atom (.load 5 5))
    (.seq (.atom s.cutoff.val) (.seq (.atom (.sub 5 6 5))
      (.ifPos 5 (s.invoke .smallSolver (s.part .exactSmall)) (s.invoke .largeSolver s.amplifiedText))))))

def text : Id → Text
  | .parse => s.part .parse | .parameters => s.part .parameters | .candidate => s.part .candidate
  | .prime => s.part .prime | .gamma => s.part .gamma | .preprocess => s.preprocessText
  | .grid => s.part .grid | .leaf => s.leafText | .merge => s.mergeText | .build => s.buildText
  | .reduceBasis => s.part .reduceBasis | .exactSmall => s.part .exactSmall
  | .terminal => s.terminalText | .guard => s.part .guard | .basic => s.basicText
  | .amplify => s.amplifiedText | .dispatch => s.dispatchText | .write => s.part .write

def source : Text := .seq (s.part .parse) (.seq (s.part .parameters)
  (.seq (s.part .candidate) (.seq (s.dispatchText) (s.part .write))))
def limit := max (lowered s.source).size s.cutoff.value

def port (a : Input) (w : Window) {i} (q : Request a i) :=
  protocol s.reduction s.smallSolver a w q

def available (red : Reduction) {a : Input} {i} (q : Request a i) (w : Window) : Prop :=
  callable red q w ∧ (i = .exactSmall → a.n < s.cutoff.value)

/-- A table of bounded executions for each pair of specified selectors. -/
def SpecCertificates := ∀ (red : Reduction) (sm : SmallSolution s.cutoff.value),
  ReductionSpec red → SmallSpec sm → ∀ (a : Input) (w : Window) {i} (q : Request a i),
    s.available red q w → Certificate (s.text i) (protocol red sm a w q)

def RefinesForS (cert : s.SpecCertificates) (red : Reduction) (sm : SmallSolution s.cutoff.value)
    (i : Id) : Prop :=
  ∀ (hr : ReductionSpec red) (hs : SmallSpec sm) (a : Input) (w : Window) (q : Request a i)
    (hc : s.available red q w) (L : ℕ), s.limit ≤ L → Contract (cert red sm hr hs a w q hc) w L

abbrev RefinesAtS (cert : s.SpecCertificates) := s.RefinesForS cert s.reduction s.smallSolver

end Image

/-- Transmit the exact output representation. The intermediary certificate's
fuel ceiling bounds the continuation on every represented supported return. -/
def Component.thenCall {α β γ : Type} {P : α → HProp} {M : β → HProp} {Q : γ → HProp}
    {dm : Memory → β} {dq : Memory → γ} {f : α → Comp β} {g : β → Comp γ}
    {t u : Text} {w : Window} {L : ℕ}
    (first : Component t ⟨α,β,P,M,dm,f⟩ w L) (second : Component u ⟨β,γ,M,Q,dq,g⟩ w L) :
    Component (.seq t u) ⟨α,γ,P,Q,dq,fun x => (f x).bind g⟩ w L := by
  let ca := first.certificate
  let cb := second.certificate
  have reaches : ∀ s, (∃ x, holds (P x) s.mem) → ∀ z ∈ (ca.exec.law s).support,
      ∃ y, holds (M y) z.2.mem := by
    rintro s ⟨x,hx⟩ z hz
    exact ⟨_,by simpa using first.refines.represents x s emp (by simpa using hx) z hz⟩
  let join : Next ca.exec cb.exec := ⟨fun _ => cb.ceiling,reaches,
    fun s hs z hz => cb.bounded z.2 (reaches s hs z hz)⟩
  exact ⟨⟨join.exec,ca.ceiling+cb.ceiling, fun s hs => Nat.add_le_add_right (ca.bounded s hs) _⟩,
    Refines.seq join first.refines second.refines⟩

/-- Run a child on one logical input, with the parked caller footprint present
through every return, time estimate and placed prefix. -/
def Component.framedInput {t : Text} {p : Protocol} {w : Window} {L : ℕ}
    (c : Component t p w L) (x : p.In) (F : HProp) :
    Component t ⟨Unit,p.Out,fun _ => p.pre x ∗ F,fun y => p.post y ∗ F,p.decode,fun _ => p.model x⟩ w L := by
  let h := c.refines.call F
  let pre := fun m => ∃ _ : Unit, holds (p.pre x ∗ F) m
  let sub : ∀ m, pre m → p.entry m := fun _ hm => ⟨x,holds_left hm.choose_spec⟩
  let ce := c.certificate
  exact ⟨⟨ce.exec.strengthen sub,ce.ceiling,fun s hs => ce.bounded s (sub _ hs)⟩,
    ⟨fun _ _ hs => ⟨(),hs⟩,h.unique,fun _ => h.represents x,fun _ => h.distribution x,
     fun _ => h.time x,fun _ => h.prefix x⟩⟩

def Component.inParent {t : Text} {q : Protocol} (w : Window) (len spill stride L : ℕ)
    (c : Component t q (w.atOffset len spill stride) L) : Component t q w L :=
  ⟨c.certificate,c.refines⟩

def Component.ensure {t : Text} {p : Protocol} {w : Window} {L : ℕ}
    (c : Component t p w L) (fact : p.Out → Prop)
    (law : ∀ x y, y ∈ (p.model x).value.support → fact y) :
    Component t {p with post := fun y h => fact y ∧ p.post y h} w L :=
  ⟨⟨c.certificate.exec,c.certificate.ceiling,c.certificate.bounded⟩,{c.refines with
    unique := fun y m hm => c.refines.unique y m (holds_mono (fun _ h => h.2) hm)
    represents := fun x s F hs z hz => holds_mono (sep_mono
      (fun _ h => ⟨law _ _ (c.refines.supported x s F hs z hz),h⟩) (fun _ h => h))
      (c.refines.represents x s F hs z hz)}⟩

/-- Inputs and outputs of an internal call have the parent pointer in physical
register zero. During the child segment the register points at the child. -/
def parentView (w c : Window) (P : HProp) : HProp := fun h =>
  h 0 = some w.ptr ∧ P (Function.update h 0 (some c.ptr))

def parked {a : Input} {i} (p : Request a i) (w c : Window) (saved : List ℤ) : HProp :=
  IsArray w.ptr ((p.payload.length : ℤ) :: p.payload) ∗
  IsArray (w.ptr+p.payload.length+1) saved ∗ ((c.ptr-1) ↦ₕ (w.ptr : ℤ))

def Site.testsTag : Site → Bool
  | .prime | .gamma | .preprocess | .root | .firstTree | .secondTree | .mergeBudget | .reportBudget => true
  | _ => false

def staged (w c : Window) (P : HProp) : HProp := fun h =>
  h 7 = some c.ptr ∧ h 8 = some 0 ∧ parentView w c P h

def resumed (site : Site) (w c : Window) (Q : HProp) : HProp := fun h =>
  parentView w c Q h ∧ ∃ flag : ℤ, h 3 = some flag ∧
    (0 < flag ↔ site.testsTag = false ∨ ∃ tag : ℤ, h (c.ptr+1) = some tag ∧ 0 ≤ tag)

def enterOps := 1
def leaveOps := 12

def enterPort (w c : Window) (P : HProp) : Protocol := fixed (staged w c P) P (costed enterOps ())

/-- The result is supported on this child input and its footprint represents
a nonempty packet whose first word encodes success or a stop reason. -/
def TaggedReturn (c : Window) (q : Protocol) (x : q.In) (y : q.Out) : Prop :=
  y ∈ (q.model x).value.support ∧
    ∃ (tag : ℤ) (tail : List ℤ), (tag = 0 ∨ ∃ e : Stop, tag = -((e.ctorIdx+1 : ℕ) : ℤ)) ∧
      (q.post y ⊢ₕ packet c (tag :: tail))

private theorem wire_taggedReturn {α} {a : Input} {c : Window} {levels : ℕ} {payload : List ℤ}
    {encode : α → List ℤ} {law : Comp (Answer α)} {x : Unit} {y : List ℤ}
    (hy : y ∈ (mapC (answerWords encode) law).value.support) :
    TaggedReturn c (wire a c levels payload (answerWords encode) law) x y := by
  refine ⟨hy, ?_⟩
  rw [value_mapC] at hy
  obtain ⟨out, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  cases out with
  | ok v => exact ⟨0, encode v, Or.inl rfl, fun _ h => h⟩
  | error e => exact ⟨_, [], Or.inr ⟨e, rfl⟩, fun _ h => h⟩

private theorem Site.taggedReturn {a : Input} {c : Window} {r : Reduction} {cutoff : ℕ}
    {sm : SmallSolution cutoff} {site : Site} (test : site.testsTag = true)
    (req : Request a site.child) {x : (protocol r sm a c req).In} {y : (protocol r sm a c req).Out}
    (hy : y ∈ ((protocol r sm a c req).model x).value.support) :
    TaggedReturn c (protocol r sm a c req) x y := by
  cases site <;> simp only [Site.testsTag, Bool.false_eq_true] at test
  all_goals cases req <;> exact wire_taggedReturn hy

def leavePort (site : Site) (w c : Window) (q : Protocol) (x : q.In) (F : HProp) : Protocol :=
  let pre (y : q.Out) : HProp := match site.testsTag with
    | true => fun h => TaggedReturn c q x y ∧ (q.post y ∗ F) h
    | false => q.post y ∗ F
  ⟨q.Out,q.Out,pre,fun y => resumed site w c (q.post y ∗ F),q.decode,
    fun y => costed leaveOps y⟩

namespace Image

/-- Every quantified request is a genuine mode of this static call. The
implementation parks initialized live words below the child's address range. -/
def AtSite (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site)
    (claim : Input → Window → Window → Protocol → HProp → Prop → ℕ → Prop) : Prop :=
  ∀ (a : Input) (w : Window) (p : Request a site.parent) (q : Request a site.child),
    s.available r p w → sized w a p.levels p.payload → site.mode q → q.domain r → q.widthOK →
    (site.child = .exactSmall → a.n < s.cutoff.value) →
    let c := childWindow p w (Site.spill p)
    ∀ saved : List ℤ, saved.length+1 ≤ Site.spill p*page a.n a.S →
      ∀ L, s.limit ≤ L → claim a w c (protocol r sm a c q) (parked p w c saved) (sized c a q.levels q.payload) L

def Adapters (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site) : Prop :=
  s.AtSite r sm site fun _ w c q F fits L => fits → ∀ x : q.In,
    Nonempty (Component (s.enter site) (enterPort w c (q.pre x ∗ F)) w L) ∧
    Nonempty (Component (s.leave site) (leavePort site w c q x F) w L)

def CallAt (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site) : Prop :=
  s.AtSite r sm site fun _ w c q F fits L => fits ∧ ∀ x : q.In, Nonempty (Component (s.call site (s.text site.child))
    ⟨Unit,q.Out,fun _ => staged w c (q.pre x ∗ F),fun y => resumed site w c (q.post y ∗ F),q.decode,
      fun _ => (costed enterOps ()).bind fun _ => (q.model x).bind fun y => costed leaveOps y⟩ w L)

/-- Assemble a single physical call before the other rows of a table exist. -/
theorem assembleOfChild (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (site : Site) (ad : s.Adapters r sm site)
    (child : ∀ a w (q : Request a site.child), s.available r q w → ∀ L, s.limit ≤ L →
      Nonempty (Component (s.text site.child) (protocol r sm a w q) w L)) :
    s.CallAt r sm site := by
  intro a w p q hp hs mode domain width small placed saved room L hl
  let c := childWindow p w (Site.spill p)
  let port := protocol r sm a c q
  let F := parked p w c saved
  have layout := (site.layout p q w hs (q.listsFit_of_domain r domain)).2.2.2
  refine ⟨layout,fun x => ?_⟩
  obtain ⟨⟨en⟩,⟨ex⟩⟩ := ad a w p q hp hs mode domain width small saved room L hl layout x
  obtain ⟨sub⟩ := child a c q ⟨⟨site.child_placement q c mode,domain,width⟩,small⟩ L hl
  let framed := sub.framedInput x F
  let inside := Component.inParent w p.payload.length (Site.spill p) (page a.n a.S) L framed
  cases ht : site.testsTag <;> simp only [leavePort, ht] at ex
  · exact ⟨en.thenCall (inside.thenCall ex)⟩
  · -- `ensure` gets the support witness from this framed child's decoded return.
    let tagged := inside.ensure (TaggedReturn c port x) (fun _ _ hy => Site.taggedReturn ht q hy)
    exact ⟨en.thenCall (tagged.thenCall ex)⟩

theorem assembleS (s : Image) (cert : s.SpecCertificates) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (hr : ReductionSpec r) (hs : SmallSpec sm) (site : Site) (ad : s.Adapters r sm site)
    (child : s.RefinesForS cert r sm site.child) : s.CallAt r sm site :=
  s.assembleOfChild r sm site ad fun a w q hc L hl =>
    ⟨⟨cert r sm hr hs a w q hc, child hr hs a w q hc L hl⟩⟩

def experiment (s : Image) (a : Input) : Comp (Option (Vec a.n)) :=
  (mapC (fun _ => ()) (Model.parse a.n (encodeBasis a.B))).bind fun _ =>
  (mapC (fun _ => ()) (configure a.B a.valid.1)).bind fun _ =>
  (costed (overhead a.n a.S) ()).bind fun _ =>
  (solve s.reduction s.smallSolver a.B a.valid).bind fun v =>
    costed (overhead a.n a.S+(FasterSVP.GDD26.encVec v.val).length) (some v.val)

/-- Join the five root components using the actual selectors and their proofs. -/
def pipelineS (s : Image) (cert : s.SpecCertificates) (a : Input)
    (redSpec : ReductionSpec s.reduction) (smallSpec : SmallSpec s.smallSolver) (h₀ : s.RefinesAtS cert .parse) (h₁ : s.RefinesAtS cert .parameters)
    (h₂ : s.RefinesAtS cert .candidate) (h₁₄ : s.RefinesAtS cert .dispatch)
    (h₁₅ : s.RefinesAtS cert .write) : Component (s.source)
      ⟨Unit,Option (Vec a.n),fun _ => raw a,published a,decodeOutput a.n,fun _ => s.experiment a⟩
      (rootWindow a) (s.limit) := by
  let atRoot {i} (q : Request a i) (hc : s.available s.reduction q (rootWindow a)) (h : s.RefinesAtS cert i) :
      Component (s.text i) (s.port a (rootWindow a) q) (rootWindow a) (s.limit) :=
    ⟨cert _ _ redSpec smallSpec a _ q hc, h redSpec smallSpec a _ q hc _ le_rfl⟩
  obtain ⟨pa,pr,se,di,wr⟩ := root_callables s.reduction a
  let dispatch := atRoot .dispatch ⟨di,by intro e; cases e⟩ h₁₄
  let readyWrite := dispatch.ensure (incumbent a) (fun _ v hv => solve_norm _ _ smallSpec _ _ v hv)
  exact (atRoot .parse ⟨pa,by intro e; cases e⟩ h₀).thenCall ((atRoot .parameters ⟨pr,by intro e; cases e⟩ h₁).thenCall
    ((atRoot .seed ⟨se,by intro e; cases e⟩ h₂).thenCall (readyWrite.thenCall (atRoot .write ⟨wr,by intro e; cases e⟩ h₁₅))))
end Image

end LinftySVP.Layered.Main
