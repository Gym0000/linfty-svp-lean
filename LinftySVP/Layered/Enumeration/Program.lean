import LinftySVP.Layered.Enumeration.Interface
import LinftySVP.Layered.Impl.Adapters
import LinftySVP.Layered.Impl.Terminal.RadixPricedFull

/-! The enumeration text table. Each internal call contains its actual child fragment. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model

inductive Part
  | coordinates | seedSet | acceptSet | keepSet | terminalStart | terminalQuery | terminalReport
  | terminalNext | terminalEnd | scalesStart | scaleNext | scalesEnd | roundsStart | roundNext
  | roundsEnd | exactSmall | radixIndex | compact
  deriving DecidableEq

/-- These sites in changed callers reuse the legacy enter/child/leave text.
Their new caller owns preparation, saved data and reception. -/
inductive SearchSite | reportBudget | prime | gamma | preprocess | root | firstTree | secondTree
  deriving DecidableEq

def SearchSite.original : SearchSite → Main.Site
  | .reportBudget => .reportBudget | .prime => .prime | .gamma => .gamma
  | .preprocess => .preprocess | .root => .root | .firstTree => .firstTree | .secondTree => .secondTree

/-- Coordinate acceptance is the single new site branching on a signed return.
All untested calls only restore their parent. Publication is a tail call. -/
def Site.flagSite : Site → Main.Site
  | .coordinates => .reportBudget
  | _ => .round

structure Image where
  base : Main.Obligations
  prices : Prices
  part : Part → Text
  prepare : Site → Text
  receive : (s : Site) → s ≠ .write → Text
  searchPrepare : SearchSite → Text
  searchReceive : SearchSite → Text

private def loadHeader : Text := block [.const 6 1, .add 5 0 6, .load 5 5]
private def loopText (start body finish : Text) : Text := .seq start (.seq (.whilePos 4 body) finish)

/-- Register 4 receives the round count n+1, computed from the packet. -/
def countText : Text := .seq loadHeader (.atom (.add 4 5 6))

namespace Image
variable (s : Image)

def call (site : Site) (child : Text) : Text :=
  .seq (Main.Impl.Adapters.enter site.flagSite) (.seq child (Main.Impl.Adapters.leave site.flagSite))

def invoke (site : Site) (interior : site ≠ .write) (child : Text) : Text :=
  .seq (s.prepare site) (.seq (call site child) (s.receive site interior))

def search (site : SearchSite) : Text :=
  let old := site.original
  .seq (s.searchPrepare site)
    (.seq (s.base.image.call old (s.base.image.text old.child)) (s.searchReceive site))

/-- Mode 0 stores the seed column's unit coordinates (`initial_unique_column`, `seed_recordWords`).
Mode 1 validates a report including ties. Mode 2 acknowledges the shared journal. -/
def candidateText : Text :=
  .seq loadHeader (.ifPos 5
    (.seq (.atom (.sub 5 5 6)) (.ifPos 5 (s.part .keepSet)
      (.seq (s.invoke .coordinates (by decide) (s.part .coordinates)) (s.part .acceptSet))))
    (s.part .seedSet))

def terminalText : Text := loopText (s.part .terminalStart)
  (.seq (s.part .terminalQuery) (.seq (s.search .reportBudget)
    (.seq (Main.Image.whenLive (.seq (s.part .terminalReport)
      (Main.Image.whenLive (s.invoke .reportUpdate (by decide) s.candidateText)))) (s.part .terminalNext))))
  (s.part .terminalEnd)

def scaleText : Text :=
  let tail := s.invoke .terminal (by decide) s.terminalText
  let guarded (site : SearchSite) (next : Text) := (.seq (s.search site) (Main.Image.whenLive next) : Text)
  guarded .prime (guarded .gamma (guarded .preprocess (guarded .root
    (guarded .firstTree (guarded .secondTree tail)))))

def basicText : Text := loopText (s.part .scalesStart) (.seq s.scaleText (s.part .scaleNext)) (s.part .scalesEnd)

def amplifyText : Text := loopText (.seq countText (s.part .roundsStart))
  (.seq (s.invoke .round (by decide) s.basicText)
    (.seq (s.invoke .roundUpdate (by decide) s.candidateText) (s.part .roundNext))) (s.part .roundsEnd)

def dispatchText : Text :=
  .seq (s.invoke .seed (by decide) s.candidateText) (.seq loadHeader
    (.seq (block [.const 6 2, .sub 5 6 5])
      (.ifPos 5 (s.invoke .smallSolver (by decide) (s.part .exactSmall))
        (s.invoke .largeSolver (by decide) s.amplifyText))))

def text : Id → Text
  | .checkCoordinates => s.part .coordinates | .candidateSet => s.candidateText
  | .terminalCollect => s.terminalText | .basicCollect => s.basicText | .amplifyCollect => s.amplifyText
  | .exactSmallAll => s.part .exactSmall | .dispatchAll => s.dispatchText
  | .radixDedup => .seq (s.part .radixIndex) (.seq Main.Impl.Terminal.Machine.sortRecords
      (.seq (s.part .compact) (s.prepare .write)))
  | .writeAll => Write.text

def source : Text :=
  .seq (s.base.image.text .parse) (.seq (s.base.image.text .parameters)
    (.seq (s.base.image.text .candidate) (.seq (s.text .dispatchAll)
      (.seq (s.text .radixDedup) (s.text .writeAll)))))

def program : Program := compileWith ctl (lowered s.source)
def limit := max (lowered s.source).size s.base.image.limit

/-- Same execution, larger cost and prefix envelope. The heap protocol and
the original code placement are preserved. -/
def liftWindow {t : Text} {q : Protocol} {u : Window} (w : Window) {L}
    (c : Component t q u L) (hi : u.hi ≤ w.hi) (width : u.width ≤ w.width) : Component t q w L := by
  have ab : addressBits (max u.hi L) ≤ addressBits (max w.hi L) := Nat.size_le_size (max_le_max_right L hi)
  have wb : (u.env L).width ≤ (w.env L).width := Nat.add_le_add_right (Nat.add_le_add width ab) 2
  have price : u.unit L ≤ w.unit L := by
    unfold Window.unit Layered.price
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ab) 1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right wb 1) 2)
  exact ⟨c.certificate, (c.refines.unit_mono price).env_mono hi wb⟩

theorem windowBounds (p : Prices) (a : Input) :
    (rootWindow a).hi ≤ (p.window a).hi ∧ (rootWindow a).width ≤ (p.window a).width := by
  change cap a.n a.S ≤ _ ∧ stdWidth a ≤ _
  unfold Prices.window Prices.vectors Prices.indexB Prices.indexA Prices.logBase
  constructor <;> dsimp <;> omega

/-- The packet and spilled words are below the child. The backlink is the
last cell before the child. The journal, when owned by the child, is in its
protocol. All additional caller data can be supplied as a separating frame. -/
def callFrame (w c : Window) (parent saved : List ℤ) : HProp :=
  IsArray w.ptr ((parent.length : ℤ) :: parent) ∗
    IsArray (w.ptr+parent.length+1) saved ∗ ((c.ptr-1) ↦ₕ (w.ptr : ℤ))

def Interior (site : Site) (claim : (a : Input) → Window → Window → (q : Protocol) →
    q.In → HProp → ℕ → Prop) : Prop :=
  ∀ a w c (req : Request a site.child), site.mode req →
    available s.prices s.base.image.reduction a c req → c.ptr < c.hi → c.hi ≤ w.hi →
    w.hi ≤ (rootWindow a).hi → w.width ≤ (rootWindow a).width →
    ∀ parent saved : List ℤ, w.ptr+parent.length+1+saved.length+1 ≤ c.ptr →
    ∀ L, s.limit ≤ L → let q := port s.prices s.base.image.reduction a c req
      ∀ x : q.In, claim a w c q x (callFrame w c parent saved) L

/-- Only the return adapter needs a port-specific proof. Its precondition at
a tested site contains K1's supported return for this invocation. -/
def ReturnAdapter (site : Site) := s.Interior site fun a w c q x F L =>
  Nonempty (Component (Main.Impl.Adapters.leave site.flagSite)
    (leavePort site.flagSite w c q x F) (s.prices.window a) L)

def CallAt (site : Site) := s.Interior site fun a w c q x F L =>
  Nonempty (Component (call site (s.text site.child))
    ⟨Unit,q.Out,fun _ => staged w c (q.pre x ∗ F),fun y => resumed site.flagSite w c (q.post y ∗ F),
      q.decode,fun _ => (costed enterOps ()).bind fun _ => (q.model x).bind fun y => costed leaveOps y⟩
    (s.prices.window a) L)

/-- Unchanged library entries. These particular proofs use the old table's
selected reduction, small solver, child certificates and K1 adapters. -/
inductive Kernel | parse | parameters | seed | prime | gamma | reduceBasis | preprocess | grid | leaf | merge | build | guard

def Kernel.id : Kernel → Main.Id
  | .parse => .parse | .parameters => .parameters | .seed => .candidate | .prime => .prime
  | .gamma => .gamma | .reduceBasis => .reduceBasis | .preprocess => .preprocess | .grid => .grid
  | .leaf => .leaf | .merge => .merge | .build => .build | .guard => .guard

theorem libraryRow (b : Main.Obligations) (i : Kernel) : b.image.RefinesAtS b.certificates i.id := by
  let inst {P} (f : b.image.ForSpecs P) := f _ _ b.reductionGeometry b.smallCorrect
  let callOld (site) := b.image.assembleS b.certificates _ _ b.reductionGeometry b.smallCorrect site (inst b.adapters site)
  have rw' := b.reducedWordsBound b.gammaWordsBound _ b.reductionGeometry
  have nw := b.nodeWordsBound _ b.reductionGeometry b.gammaSpan rw'
  have lw := b.listWordsBound _ b.reductionGeometry nw
  have geom := gridGeometry_of_span _ b.gammaSpan b.reductionGeometry
  have gr := inst b.grid b.gammaSpan geom rw' nw
  have gu := inst b.guard
  have le := inst b.leaf geom nw (callOld .leafLimit gu)
  have me := inst b.merge geom lw (callOld .mergeBudget gu) (callOld .mergeLimit gu)
  cases i with
  | parse => exact inst b.parse
  | parameters => exact inst b.parameters
  | seed => exact inst b.candidate
  | prime => exact inst b.prime
  | gamma => exact inst b.gamma b.gammaWordsBound
  | reduceBasis => exact b.reduceBasis
  | preprocess => exact inst b.preprocess b.gammaSpan b.gammaWordsBound rw' (callOld .reduction b.reduceBasis)
  | grid => exact gr
  | leaf => exact le
  | merge => exact me
  | build => exact inst b.build geom nw lw (callOld .offset gr) (callOld .leaf le) (callOld .merge me)
  | guard => exact gu

/-- Transport a real library row to its enumerator placement. In particular
the caller may pass the persistent journal as the external frame F. -/
def library (i : Kernel) (a : Input) (w : Window) (q : Main.Request a i.id)
    (ok : s.base.image.available s.base.image.reduction q w) {L : ℕ} (hl : s.limit ≤ L)
    (hi : w.hi ≤ (s.prices.window a).hi) (width : w.width ≤ (s.prices.window a).width) :
    Component (s.base.image.text i.id) (s.base.image.port a w q) (s.prices.window a) L :=
  let b := s.base
  liftWindow _ ⟨b.certificates _ _ b.reductionGeometry b.smallCorrect a w q ok,
    libraryRow b i _ _ a w q ok L ((Nat.le_max_right ..).trans hl)⟩ hi width

theorem originalCall (site : SearchSite) :
    s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver site.original := by
  let b := s.base
  apply b.image.assembleS b.certificates _ _ b.reductionGeometry b.smallCorrect _ (b.adapters _ _ b.reductionGeometry b.smallCorrect _)
  cases site with
  | reportBudget => exact libraryRow b .guard
  | prime => exact libraryRow b .prime
  | gamma => exact libraryRow b .gamma
  | preprocess => exact libraryRow b .preprocess
  | root => exact libraryRow b .grid
  | firstTree | secondTree => exact libraryRow b .build

end Image
end LinftySVP.Layered.Enumeration
