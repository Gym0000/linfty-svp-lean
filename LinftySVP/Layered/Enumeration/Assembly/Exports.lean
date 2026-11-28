import LinftySVP.Layered.Enumeration.Theorem

/-! # Row export protocol, with shared helper lemmas

Each physical lane exports its owned texts as data, a callback requirement, and
its row for **every** image that installs those texts. The frozen field types
of `Obligations` are copied verbatim after the two extra premises
`code.Installed s` and `Covers s.prices need`.

Prices are chosen once, at assembly, in this order:
1. `Layout` (`coordinate`, `slotPoly`): explicit numerals from the resources lane.
   The root `prepare .seed` text embeds them, so `DispatchCode` is a function of
   the layout; no other text may depend on any price.
2. `callback := Polynomial.supList` of every row's `Need` at that layout.
3. `basic := resources.basicFor callback`.

Text ownership follows `Site.parent`: the parent row owns `prepare/receive` of its
child calls. `terminalCollect` owns the `.reportBudget` search site and
`basicCollect` the six other search sites. The 18 parts, 9 prepare texts, 8
receive texts and 7 search sites are each owned exactly once; `Exports.image`
is the exhaustive table and every `Installed` holds by `rfl`.
`Exports.obligations` and `main_of_exports` show that the exports compose. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm Structured

/-! ## Prices -/

/-- A pointwise upper bound of two price monomials (`1 ≤ X`). -/
def Polynomial.sup (p q : Polynomial) : Polynomial :=
  ⟨p.coefficient + q.coefficient, max p.degree q.degree⟩

theorem Polynomial.le_sup_left (p q : Polynomial) (a : Main.Input) :
    p.atInput a ≤ (p.sup q).atInput a := by
  simp only [Polynomial.atInput, Polynomial.sup]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right a.positive (le_max_left _ _))

theorem Polynomial.le_sup_right (p q : Polynomial) (a : Main.Input) :
    q.atInput a ≤ (p.sup q).atInput a := by
  simp only [Polynomial.atInput, Polynomial.sup]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right a.positive (le_max_right _ _))

def Polynomial.supList : List Polynomial → Polynomial
  | [] => ⟨0, 0⟩
  | p :: ps => p.sup (Polynomial.supList ps)

theorem Polynomial.le_supList {ps : List Polynomial} {p : Polynomial} (h : p ∈ ps)
    (a : Main.Input) : p.atInput a ≤ (Polynomial.supList ps).atInput a := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Polynomial.le_sup_left _ _ a
    · exact (ih h).trans (Polynomial.le_sup_right _ _ a)

/-- The two monomials that enter program text. -/
structure Layout where
  coordinate : Polynomial
  slotPoly : Polynomial

def Prices.layout (p : Prices) : Layout := ⟨p.coordinate, p.slotPoly⟩

def Layout.prices (L : Layout) (callback basic : Polynomial) : Prices :=
  ⟨L.coordinate, L.slotPoly, callback, basic⟩

/-- A row's lower bound on the callback price. It may read the layout only. -/
abbrev Need := Layout → Polynomial

def Covers (p : Prices) (need : Need) : Prop :=
  ∀ a, (need p.layout).atInput a ≤ p.callback.atInput a

/-! ## Shared layout, handle-width, packet-capacity and coordinate lemmas -/

theorem Prices.handle_addresses_lt (p : Prices) (a : Main.Input) :
    p.logBase a < (p.window a).hi ∧ p.indexA a < (p.window a).hi ∧
      p.indexB a < (p.window a).hi ∧ p.vectors a < (p.window a).hi ∧
      p.slots a < (p.window a).hi := by
  unfold Prices.window Prices.vectors Prices.indexB Prices.indexA Prices.logBase
  dsimp only
  omega

private theorem nat_bits_le_self (k : ℕ) : bits (k : ℤ) ≤ k := by
  simp only [bits, FasterSVP.RAM.bits]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem Prices.handle_bits_zero (p : Prices) (a : Main.Input) {z : ℤ} (hz : z ∈ p.handle a) :
    bits z ≤ ((p.window a).env 0).width := by
  have hlt := p.handle_addresses_lt a
  have hstd : Main.stdWidth a ≤ ((p.window a).env 0).width := by
    simp [Main.Window.env, Prices.window]; omega
  have hkw : p.keyWidth a ≤ ((p.window a).env 0).width := by
    simp [Main.Window.env, Prices.window]; omega
  have hns : a.n ≤ Main.stdWidth a ∧ a.S ≤ Main.stdWidth a := by
    let b := a.n + a.S + Main.payloadBits a + 2
    have hb6 : b ≤ 100 * b ^ 6 :=
      (Nat.le_self_pow (by decide : 6 ≠ 0) b).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100))
    unfold Main.stdWidth
    exact ⟨(show a.n ≤ b by dsimp [b]; omega).trans hb6,
      (show a.S ≤ b by dsimp [b]; omega).trans hb6⟩
  simp only [Prices.handle, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (nat_bits_le_self a.n).trans (hns.1.trans hstd)
  · exact (nat_bits_le_self a.S).trans (hns.2.trans hstd)
  · have hH : p.coordinate.atInput a ≤ p.keyWidth a := by
      unfold Prices.keyWidth
      exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ a.valid.1)
    exact (nat_bits_le_self _).trans (hH.trans hkw)
  · exact Write.addrWidth (p.window a) hlt.1.le
  · exact Write.addrWidth (p.window a) hlt.2.2.2.2.le
  · exact Write.addrWidth (p.window a) hlt.2.2.2.1.le

theorem Prices.layout_literal_bits (p : Prices) (a : Main.Input) :
    bits ((p.coordinate.coefficient + 1 : ℕ) : ℤ) ≤ ((p.window a).env 0).width ∧
      bits (p.coordinate.degree : ℤ) ≤ ((p.window a).env 0).width ∧
      bits ((p.slotPoly.coefficient + 1 : ℕ) : ℤ) ≤ ((p.window a).env 0).width ∧
      bits (p.slotPoly.degree : ℤ) ≤ ((p.window a).env 0).width := by
  have hn1 : 1 ≤ a.n := a.valid.1
  have hX2 : 2 ≤ a.X := by unfold Main.Input.X; omega
  have hlt := p.handle_addresses_lt a
  have hH_kw : p.coordinate.atInput a ≤ ((p.window a).env 0).width := by
    have hH : p.coordinate.atInput a ≤ p.keyWidth a :=
      (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn1)
    simp only [Main.Window.env, Prices.window]; omega
  have hc1 : p.coordinate.coefficient + 1 ≤ p.coordinate.atInput a := by
    unfold Polynomial.atInput
    exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ a.positive)
  have hd1 : p.coordinate.degree ≤ p.coordinate.atInput a := by
    unfold Polynomial.atInput
    have hpow : p.coordinate.degree ≤ a.X ^ p.coordinate.degree :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX2 _)
    exact hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h3pos : 1 ≤ 3 ^ a.n := Nat.one_le_pow _ _ (by decide)
  have hc2 : p.slotPoly.coefficient + 1 ≤ p.slots a := by
    unfold Prices.slots Polynomial.atInput
    have h1 : p.slotPoly.coefficient + 1 ≤ (p.slotPoly.coefficient + 1) * a.X ^ p.slotPoly.degree :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ a.positive)
    exact (h1.trans (Nat.le_mul_of_pos_left _ h3pos)).trans (Nat.le_add_left _ 2)
  have hd2 : p.slotPoly.degree ≤ p.slots a := by
    unfold Prices.slots Polynomial.atInput
    have hpow : p.slotPoly.degree ≤ a.X ^ p.slotPoly.degree :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX2 _)
    exact ((hpow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans
      (Nat.le_mul_of_pos_left _ h3pos)).trans (Nat.le_add_left _ 2)
  exact ⟨(nat_bits_le_self _).trans (hc1.trans hH_kw),
    (nat_bits_le_self _).trans (hd1.trans hH_kw),
    Write.addrWidth (p.window a) (hc2.trans hlt.2.2.2.2.le),
    Write.addrWidth (p.window a) (hd2.trans hlt.2.2.2.2.le)⟩

theorem extra_handle_fits_pages (p : Prices) (a : Main.Input)
    (b : Main.Candidate a.B) (x : Vec a.n) :
    ([1] ++ Main.Model.wordsB a.B ++ Main.Model.wordsV b.val ++ Main.Model.wordsV x ++ p.handle a).length + 1 ≤
        Main.page a.n a.S ∧
      (Main.Model.wordsB a.B ++ p.handle a).length + 1 ≤ Main.page a.n a.S ∧
      ([2] ++ p.handle a).length + 1 ≤ Main.page a.n a.S := by
  have hcap := Main.packet_capacity a.n a.S
  have hwV : ∀ v : Vec a.n, (Main.Model.wordsV v).length = 2 * a.n := fun v => by
    simp [Main.Model.wordsV, Main.Model.wordsQ, List.length_flatten, List.map_ofFn,
      Function.comp_def, Nat.mul_comm]
  have hwB : (Main.Model.wordsB a.B).length = 1 + 2 * (a.n * a.n) := by
    simp [Main.Model.wordsB, List.length_flatten, List.map_ofFn, Function.comp_def, hwV]
    ring
  simp only [Main.packetPadding] at hcap
  simp only [Prices.handle, List.length_append, List.length_cons, List.length_nil, hwB, hwV]
  exact ⟨by omega, by omega, by omega⟩

theorem coord_latticeMap_pub {n : ℕ} {B : RationalBasis n} (hB : B.det ≠ 0)
    (z : Fin n → ℤ) : coord B (latticeMap B z) = z := by
  ext i
  unfold coord
  rw [Implementation.rationalCoordinates_latticeMap B hB]
  exact Rat.num_intCast (z i)

theorem latticeMap_coord_pub {n : ℕ} {B : RationalBasis n} (hB : B.det ≠ 0)
    {v : Vec n} (hv : v ∈ lattice B) : latticeMap B (coord B v) = v := by
  obtain ⟨z, rfl⟩ := (mem_lattice_iff B v).mp hv
  exact congrArg (latticeMap B) (coord_latticeMap_pub hB z)

theorem terminal_payload_widthOK (b : Main.Obligations) (a : Main.Input)
    (g : Main.Model.GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n))
    (best : Main.Candidate a.B)
    (ht : Main.TerminalAt b.image.reduction a g z xs ys) (hb : Main.incumbent a best) :
    (Main.Request.terminal g z xs ys best).widthOK := by
  let r := b.image.reduction
  have rw' := b.reducedWordsBound b.gammaWordsBound r b.reductionGeometry
  have nw := b.nodeWordsBound r b.reductionGeometry b.gammaSpan rw'
  have lw := b.listWordsBound r b.reductionGeometry nw
  obtain ⟨⟨ell, he, hroot⟩, hxs, hys⟩ := ht
  have hnode : Main.NodeAt r a g (Main.Model.treeDepth a.n) z := Main.NodeAt.root he hroot
  obtain ⟨g', hred, hret⟩ := hroot
  obtain ⟨rfl, _⟩ := Main.Model.root_return hret
  intro w hw
  simp only [Main.Request.payload, Main.gridWords, List.mem_append] at hw
  rcases hw with ((((hw | ((hw | hw) | hw)) | hw) | hw) | hw) | hw
  · exact Main.seeded_bits a (List.mem_append_left _ (List.mem_append_left _ hw))
  · exact rw' a ell he g' hred w hw
  · exact Main.seeded_bits a (List.mem_append_left _ (List.mem_append_right _
      (by simp [Main.Model.configWords, Main.Model.parameters]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ell, he, hw⟩)))))))
  · exact Main.root_mesh_bits r a he ⟨g', hred, hret⟩ w hw
  · exact nw a _ (Main.Model.treeDepth a.n) z hnode w hw
  · exact lw a _ (Main.Model.treeDepth a.n) z hnode xs hxs w hw
  · exact lw a _ (Main.Model.treeDepth a.n) z hnode ys hys w hw
  · exact Main.incumbent_bits a best hb w hw

/-! ## Owned texts -/

structure CollectCode where
  coordinates : Main.Text
  seedSet : Main.Text
  acceptSet : Main.Text
  keepSet : Main.Text
  prepareCoordinates : Main.Text
  receiveCoordinates : Main.Text

def CollectCode.Installed (c : CollectCode) (s : Image) : Prop :=
  s.part .coordinates = c.coordinates ∧ s.part .seedSet = c.seedSet ∧
  s.part .acceptSet = c.acceptSet ∧ s.part .keepSet = c.keepSet ∧
  s.prepare .coordinates = c.prepareCoordinates ∧
  ∀ h, s.receive .coordinates h = c.receiveCoordinates

structure TerminalCode where
  start : Main.Text
  query : Main.Text
  report : Main.Text
  next : Main.Text
  finish : Main.Text
  prepareUpdate : Main.Text
  receiveUpdate : Main.Text
  prepareBudget : Main.Text
  receiveBudget : Main.Text

def TerminalCode.Installed (c : TerminalCode) (s : Image) : Prop :=
  s.part .terminalStart = c.start ∧ s.part .terminalQuery = c.query ∧
  s.part .terminalReport = c.report ∧ s.part .terminalNext = c.next ∧
  s.part .terminalEnd = c.finish ∧ s.prepare .reportUpdate = c.prepareUpdate ∧
  (∀ h, s.receive .reportUpdate h = c.receiveUpdate) ∧
  s.searchPrepare .reportBudget = c.prepareBudget ∧ s.searchReceive .reportBudget = c.receiveBudget

/-- `searchPrepare/searchReceive` are read only on the six sites other than `.reportBudget`. -/
structure BasicCode where
  start : Main.Text
  next : Main.Text
  finish : Main.Text
  prepareTerminal : Main.Text
  receiveTerminal : Main.Text
  searchPrepare : SearchSite → Main.Text
  searchReceive : SearchSite → Main.Text

def BasicCode.Installed (c : BasicCode) (s : Image) : Prop :=
  s.part .scalesStart = c.start ∧ s.part .scaleNext = c.next ∧ s.part .scalesEnd = c.finish ∧
  s.prepare .terminal = c.prepareTerminal ∧ (∀ h, s.receive .terminal h = c.receiveTerminal) ∧
  ∀ k : SearchSite, k ≠ .reportBudget →
    s.searchPrepare k = c.searchPrepare k ∧ s.searchReceive k = c.searchReceive k

structure AmplifyCode where
  start : Main.Text
  next : Main.Text
  finish : Main.Text
  prepareRound : Main.Text
  receiveRound : Main.Text
  prepareUpdate : Main.Text
  receiveUpdate : Main.Text

def AmplifyCode.Installed (c : AmplifyCode) (s : Image) : Prop :=
  s.part .roundsStart = c.start ∧ s.part .roundNext = c.next ∧ s.part .roundsEnd = c.finish ∧
  s.prepare .round = c.prepareRound ∧ (∀ h, s.receive .round h = c.receiveRound) ∧
  s.prepare .roundUpdate = c.prepareUpdate ∧ ∀ h, s.receive .roundUpdate h = c.receiveUpdate

structure SmallCode where
  exactSmall : Main.Text

def SmallCode.Installed (c : SmallCode) (s : Image) : Prop := s.part .exactSmall = c.exactSmall

structure DispatchCode where
  prepareSeed : Main.Text
  receiveSeed : Main.Text
  prepareSmall : Main.Text
  receiveSmall : Main.Text
  prepareLarge : Main.Text
  receiveLarge : Main.Text

def DispatchCode.Installed (c : DispatchCode) (s : Image) : Prop :=
  s.prepare .seed = c.prepareSeed ∧ (∀ h, s.receive .seed h = c.receiveSeed) ∧
  s.prepare .smallSolver = c.prepareSmall ∧ (∀ h, s.receive .smallSolver h = c.receiveSmall) ∧
  s.prepare .largeSolver = c.prepareLarge ∧ ∀ h, s.receive .largeSolver h = c.receiveLarge

structure RadixCode where
  index : Main.Text
  compact : Main.Text
  prepareWrite : Main.Text

def RadixCode.Installed (c : RadixCode) (s : Image) : Prop :=
  s.part .radixIndex = c.index ∧ s.part .compact = c.compact ∧ s.prepare .write = c.prepareWrite

/-! ## What each lane exports -/

structure CollectExport where
  code : CollectCode
  needCheck : Need
  needCandidate : Need
  checkRow : ∀ s : Image, code.Installed s → Covers s.prices needCheck →
    ResourceBounds s.prices s.base → s.Row .checkCoordinates
  candidateRow : ∀ s : Image, code.Installed s → Covers s.prices needCandidate →
    ResourceBounds s.prices s.base → s.CallAt .coordinates → s.Row .candidateSet

structure TerminalExport where
  code : TerminalCode
  need : Need
  row : ∀ s : Image, code.Installed s → Covers s.prices need → ResourceBounds s.prices s.base →
    s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver .reportBudget →
    s.CallAt .reportUpdate → s.Row .terminalCollect

structure BasicExport where
  code : BasicCode
  need : Need
  row : ∀ s : Image, code.Installed s → Covers s.prices need → ResourceBounds s.prices s.base →
    (∀ k : SearchSite, k ≠ .reportBudget →
      s.base.image.CallAt s.base.image.reduction s.base.image.smallSolver k.original) →
    s.CallAt .terminal → s.Row .basicCollect

structure AmplifyExport where
  code : AmplifyCode
  need : Need
  row : ∀ s : Image, code.Installed s → Covers s.prices need → ResourceBounds s.prices s.base →
    s.CallAt .round → s.CallAt .roundUpdate → s.Row .amplifyCollect

structure SmallExport where
  code : SmallCode
  need : Need
  row : ∀ s : Image, code.Installed s → Covers s.prices need → ResourceBounds s.prices s.base →
    s.Row .exactSmallAll

/-- The root computes the six-word handle, so this one code may read the layout. -/
structure DispatchExport where
  code : Layout → DispatchCode
  need : Need
  row : ∀ s : Image, (code s.prices.layout).Installed s → Covers s.prices need →
    ResourceBounds s.prices s.base →
    s.CallAt .seed → s.CallAt .smallSolver → s.CallAt .largeSolver → s.Row .dispatchAll

structure RadixExport where
  code : RadixCode
  need : Need
  row : ∀ s : Image, code.Installed s → Covers s.prices need → ResourceBounds s.prices s.base →
    s.RadixRow

/-- `layout` must be explicit numerals. `basicFor` may be noncomputable, since
`basic` never enters program text. -/
structure ResourcesExport (base : Main.Obligations) where
  layout : Layout
  basicFor : Polynomial → Polynomial
  bounds : ∀ callback, ResourceBounds (layout.prices callback (basicFor callback)) base

/-! ## Composition -/

structure Exports (base : Main.Obligations) where
  collect : CollectExport
  terminal : TerminalExport
  basic : BasicExport
  amplify : AmplifyExport
  small : SmallExport
  dispatch : DispatchExport
  radix : RadixExport
  resources : ResourcesExport base

namespace Exports
variable {base : Main.Obligations} (e : Exports base)

def needs (L : Layout) : List Polynomial :=
  [e.collect.needCheck L, e.collect.needCandidate L, e.terminal.need L, e.basic.need L,
    e.amplify.need L, e.small.need L, e.dispatch.need L, e.radix.need L]

def prices : Prices :=
  let L := e.resources.layout
  let cb := Polynomial.supList (e.needs L)
  L.prices cb (e.resources.basicFor cb)

/-- The unique text table. -/
def image : Image where
  base := base
  prices := e.prices
  part
    | .coordinates => e.collect.code.coordinates
    | .seedSet => e.collect.code.seedSet
    | .acceptSet => e.collect.code.acceptSet
    | .keepSet => e.collect.code.keepSet
    | .terminalStart => e.terminal.code.start
    | .terminalQuery => e.terminal.code.query
    | .terminalReport => e.terminal.code.report
    | .terminalNext => e.terminal.code.next
    | .terminalEnd => e.terminal.code.finish
    | .scalesStart => e.basic.code.start
    | .scaleNext => e.basic.code.next
    | .scalesEnd => e.basic.code.finish
    | .roundsStart => e.amplify.code.start
    | .roundNext => e.amplify.code.next
    | .roundsEnd => e.amplify.code.finish
    | .exactSmall => e.small.code.exactSmall
    | .radixIndex => e.radix.code.index
    | .compact => e.radix.code.compact
  prepare
    | .coordinates => e.collect.code.prepareCoordinates
    | .reportUpdate => e.terminal.code.prepareUpdate
    | .terminal => e.basic.code.prepareTerminal
    | .round => e.amplify.code.prepareRound
    | .roundUpdate => e.amplify.code.prepareUpdate
    | .seed => (e.dispatch.code e.resources.layout).prepareSeed
    | .smallSolver => (e.dispatch.code e.resources.layout).prepareSmall
    | .largeSolver => (e.dispatch.code e.resources.layout).prepareLarge
    | .write => e.radix.code.prepareWrite
  receive site _ := match site with
    | .coordinates => e.collect.code.receiveCoordinates
    | .reportUpdate => e.terminal.code.receiveUpdate
    | .terminal => e.basic.code.receiveTerminal
    | .round => e.amplify.code.receiveRound
    | .roundUpdate => e.amplify.code.receiveUpdate
    | .seed => (e.dispatch.code e.resources.layout).receiveSeed
    | .smallSolver => (e.dispatch.code e.resources.layout).receiveSmall
    | .largeSolver => (e.dispatch.code e.resources.layout).receiveLarge
    | .write => .skip
  searchPrepare
    | .reportBudget => e.terminal.code.prepareBudget
    | k => e.basic.code.searchPrepare k
  searchReceive
    | .reportBudget => e.terminal.code.receiveBudget
    | k => e.basic.code.searchReceive k

theorem covers {need : Need} (mem : need e.resources.layout ∈ e.needs e.resources.layout) :
    Covers e.image.prices need :=
  fun a => Polynomial.le_supList mem a

theorem basicInstalled : e.basic.code.Installed e.image := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro k hk
  cases k
  · exact absurd rfl hk
  all_goals exact ⟨rfl, rfl⟩

/-- The exports compose into the frozen obligations record. -/
def obligations : Obligations where
  image := e.image
  resources := e.resources.bounds _
  checkCoordinates := e.collect.checkRow e.image ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    (e.covers (by simp [needs]))
  candidateSet := e.collect.candidateRow e.image ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    (e.covers (by simp [needs]))
  terminalCollect := e.terminal.row e.image ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    (e.covers (by simp [needs]))
  basicCollect := e.basic.row e.image e.basicInstalled (e.covers (by simp [needs]))
  amplifyCollect := e.amplify.row e.image ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩
    (e.covers (by simp [needs]))
  exactSmallAll := e.small.row e.image rfl (e.covers (by simp [needs]))
  dispatchAll := e.dispatch.row e.image
    ⟨rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩ (e.covers (by simp [needs]))
  radixDedup := e.radix.row e.image ⟨rfl, rfl, rfl⟩ (e.covers (by simp [needs]))

theorem main_of_exports : AllShortestSpec (program e.obligations) :=
  main_of_obligations _

end Exports
end LinftySVP.Layered.Enumeration
