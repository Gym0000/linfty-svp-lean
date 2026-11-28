import LinftySVP.Layered.Main.Program

/-! Paper premises on specified experiments. All universal constants precede
all inputs. Only the fixed image and its certified returns carry data. -/
noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured Model
open scoped Classical ENNReal
abbrev SourceOfFailure := LinftySVP.Main.FailureSource

def LossAt (red : Reduction) (i : SourceOfFailure) (N : ℕ) : Prop := ∀ a : Input, N ≤ a.n →
  (basic red a.B a.valid).value.toOuterMeasure (bad a.B a.valid i) ≤ (1/18 : ℝ≥0∞)

def Covered (red : Reduction) : Prop := ∀ a : Input, ∀ s ∈ (basic red a.B a.valid).value.support,
  s ∉ good a.B → ∃ i, s ∈ bad a.B a.valid i

def Admissible {n} (d : GridData n) : Prop := 0 < d.ell ∧ 0 < d.delta ∧ d.gamma.basis.det ≠ 0 ∧
  latticeSubgroup d.gamma.basis ≤ Grid.grid n d.delta ∧
  (Superlattice.exactColumnRadius d.gamma.basis : ℚ) ≤ fmax n d.ell ∧
  (∃ u : ℤ, d.ell/(2*d.delta) = u) ∧ (∀ j ≤ treeDepth n,
    ∃ u : ℤ, rationalWidth n d.ell j/(6*d.delta) = u) ∧ d.delta/d.ell ≤ 1/(n : ℚ)^10

def GridGeometry (red : Reduction) : Prop := ∀ a : Input, ∀ ell ∈ scaleGrid a.B a.valid.1,
  ∀ d z, RootAt red a ell d z → d.gamma.p.Prime → Admissible d ∧ z ∈ Grid.grid a.n d.delta

/-- Identify the normalized-pivot basis actually generated at C4. -/
def GammaSpan : Prop := ∀ a : Input, ∀ ell ∈ scaleGrid a.B a.valid.1, ∀ g, GammaAt a ell g → g.p.Prime →
  g.basis.det ≠ 0 ∧ latticeSubgroup g.basis =
    Superlattice.superlattice a.B g.p (fun i => (g.u i : ℤ))

theorem gridGeometry_of_span (red : Reduction) (span : GammaSpan) (spec : ReductionSpec red) :
    GridGeometry red := by
  rintro a ell he d z ⟨g,⟨g₀,hg₀,hred⟩,hz⟩ prime
  obtain ⟨A,hA,rfl,check⟩ := reduced_return hred
  obtain ⟨rfl,hz⟩ := root_return hz
  have hspan := span a ell he g₀ hg₀ prime
  have hpos : 0 < g₀.p := prime.pos
  have valid : ValidInput g₀.basis := ⟨a.valid.1,hspan.1⟩
  simp only [reduced,ite_eq_left valid,costed_value,PMF.mem_support_pure_iff,Option.some.injEq] at hA
  have geometry : Preprocessing.Geometry g₀.basis A := by
    rw [hA]
    simpa [Preprocessing.Geometry,Preprocessing.reductionFactor,Model.reductionFactor] using spec g₀.basis valid
  have gl : latticeSubgroup A ≤ Grid.grid a.n (mesh a.B g₀.p ell) := by
    have eqn : latticeSubgroup A = latticeSubgroup g₀.basis := SetLike.ext' geometry.1
    rw [eqn,hspan.2]
    exact Implementation.superlattice_le_scheduledGrid a.B g₀.p ell a.valid.1 hpos _
  have pos := scaleGrid_positive a.B a.valid.1 a.valid.2 he
  have al := Implementation.scheduledMesh_alignment a.B g₀.p ell a.valid.1 hpos
  refine ⟨⟨pos,Implementation.scheduledMesh_pos _ _ _ a.valid.1 hpos,geometry.det_ne_zero hspan.1,
    gl,check,al.1,fun j hj => al.2 ⟨j,?_⟩,Implementation.scheduledMesh_div_scale_le _ _ _ a.valid.1 hpos pos⟩,
    shift_grid gl hz⟩
  rw [treeDepth_eq] at hj
  rw [← computedDepth_eq_depth]; omega

def GridUniform : Prop := ∀ (n : ℕ) (d : GridData n), Admissible d →
  ∀ v ∈ Grid.grid n d.delta, (idealShift d).toOuterMeasure {z | z-v ∈ lattice d.gamma.basis} =
    (Nat.card (Grid.GridQuotient d.gamma.basis d.delta) : ℝ≥0∞)⁻¹

def radiusAt {n} (d : GridData n) (k : ℕ) := rationalWidth n d.ell (treeDepth n-k)
def factorAt {n} (d : GridData n) : ℕ → ℝ
  | 0 => 1
  | k+1 => (factorAt d k)^2*(1 + Analysis.theta d.gamma.basis (radiusAt d k) + (2:ℝ)^(n+1)/N n)

/-- Every count is an occurrence count. For x=y the second count removes one
identifier. Moment identities apply to the unrestricted, fixed reference law. -/
def MomentsAt {n} (d : GridData n) (k : ℕ) (c : Vec n) : Prop :=
  let law := idealBuild d k c
  let valid := fun x => x ∈ cube (radiusAt d k) ∧ x-c ∈ lattice d.gamma.basis
  let A := ENNReal.ofReal ((N n : ℝ)*covolume d.gamma.basis/(2*(radiusAt d k : ℝ))^n)
  (∀ xs ∈ law.support, ∀ x ∈ xs, valid x) ∧
  (∀ x, valid x → (∑' xs, law xs * (xs.count x : ℝ≥0∞)) = A) ∧
  ∀ x y, valid x → valid y → (∑' xs, law xs * (xs.count x : ℝ≥0∞) *
    ((xs.count y - if x = y then 1 else 0 : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal (factorAt d k)*A^2

def TreeMoments : Prop := ∀ (n : ℕ) (d : GridData n), 1 ≤ n → Admissible d →
  ∀ k ≤ treeDepth n, ∀ c ∈ Grid.grid n d.delta, MomentsAt d k c

def TreeComparison : Prop := ∀ (a : Input) (d : GridData a.n), Admissible d →
  ∀ k ≤ treeDepth a.n, ∀ c ∈ Grid.grid a.n d.delta, ∀ xs,
    (build a.S d k c).value (.ok xs) ≤ idealBuild d k c xs

def Interrupted (a : Input) (why : Stop) : Set (BasicResult a.B) := {s | ∃ v ∈ s.visits,
  v.ell = chosenScale a.B a.valid ∧ (∀ p ∈ v.tested, p.Prime) ∧ (∀ g ∈ v.draw, ¬badGamma a.B v.ell g) ∧ v.stop = some why}
def InterruptionLoss (red : Reduction) (why : Stop) (k : ℕ) : Prop := ∀ a : Input, k ≤ a.n →
  (basic red a.B a.valid).value.toOuterMeasure (Interrupted a why) ≤ (1/36 : ℝ≥0∞)

/-- Phase budgets range over successful intermediate values of the same trial.
The two trees have the same root. Aborts are included in each phase's OpsLe. -/
inductive CostKind | prime | gamma | reduction | grid | tree | terminal deriving DecidableEq
instance : Fintype CostKind where
  elems := {.prime,.gamma,.reduction,.grid,.tree,.terminal}
  complete i := by cases i <;> simp
inductive Job (a : Input)
  | prime (ell : ℚ) | gamma (p : ℕ) | reduction (ell : ℚ) (g : Gamma a.n)
  | grid (ell : ℚ) (g : Gamma a.n) | tree (d : GridData a.n) (z : Vec a.n)
  | terminal (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (b : Candidate a.B)

def Job.kind {a} : Job a → CostKind
  | .prime _ => .prime | .gamma _ => .gamma | .reduction .. => .reduction
  | .grid .. => .grid | .tree .. => .tree | .terminal .. => .terminal

def Job.reached (red : Reduction) (a : Input) (ell : ℚ) : Job a → Prop
  | .prime v => v = ell | .gamma p => PrimeAt a ell p
  | .reduction v g => v = ell ∧ GammaAt a ell g | .grid v g => v = ell ∧ ReducedAt red a ell g
  | .tree d z => RootAt red a ell d z
  | .terminal d z xs ys _ => RootAt red a ell d z ∧
      Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support ∧
      Except.ok ys ∈ (build a.S d (treeDepth a.n) z).value.support

def Job.fits (red : Reduction) (a : Input) (K : ℕ) : Job a → Prop
  | .prime ell => (primeSearch a.B ell).OpsLe K | .gamma p => (Model.gamma a.B p).OpsLe K
  | .reduction ell g => (preprocess red a.S ell g).OpsLe K | .grid ell g => (root a.B g ell).OpsLe K
  | .tree d z => (build a.S d (treeDepth a.n) z).OpsLe K
  | .terminal d z xs ys b => (Model.terminal d z xs ys b).OpsLe K

def PhaseCost (red : Reduction) (i : CostKind) : Prop := ∃ C k : ℕ, ∀ (a : Input)
  (ell : ℚ), ell ∈ scaleGrid a.B a.valid.1 → ∀ j : Job a, j.kind = i → j.reached red a ell →
    j.fits red a (exponentialPolyBound C k a.n a.S)

def WordBound (a : Input) (xs : List ℤ) := ∀ z ∈ xs, bits z ≤ payloadBits a

def GammaWordsBound : Prop := ∀ a : Input, ∀ ell ∈ scaleGrid a.B a.valid.1,
  ∀ g, GammaAt a ell g → WordBound a (gammaWords g)

def ReducedWordsBound (r : Reduction) : Prop := ∀ a : Input, ∀ ell ∈ scaleGrid a.B a.valid.1,
  ∀ g, ReducedAt r a ell g → WordBound a (gammaWords g)

def NodeWordsBound (r : Reduction) : Prop := ∀ a : Input, ∀ d k c, NodeAt r a d k c → WordBound a (wordsV c)
def ListWordsBound (r : Reduction) : Prop := ∀ a : Input, ∀ d k c, NodeAt r a d k c →
  ∀ xs, Except.ok xs ∈ (build a.S d k c).value.support → WordBound a (listWords xs)
def ReportWordsBound (r : Reduction) : Prop := ∀ a : Input, ∀ d z, NodeAt r a d (treeDepth a.n) z →
  ∀ xs ys, Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support →
    Except.ok ys ∈ (build a.S d (treeDepth a.n) z).value.support →
    ∀ x ∈ xs, ∀ y ∈ ys, WordBound a (wordsV (x-y))

def ReductionCost (red : Reduction) : Prop := ∃ C k : ℕ, ∀ (a : Input) (ell : ℚ),
  ell ∈ scaleGrid a.B a.valid.1 → ∀ g, GammaAt a ell g → ValidInput g.basis →
    red.cost g.basis ≤ exponentialPolyBound C k a.n a.S
def SmallCost (s : Image) : Prop := ∃ C k : ℕ, ∀ a : Input, a.n < s.cutoff.value →
  s.smallSolver.cost a.B ≤ exponentialPolyBound C k a.n a.S

/-- Mathematical consumers and caller code must work for every allowed choice.
Only the two primitive implementation contracts name the actual selectors. -/
def ForReductions (P : Reduction → Prop) := ∀ r, ReductionSpec r → P r
def Image.ForSpecs (s : Image) (P : Reduction → SmallSolution s.cutoff.value → Prop) :=
  ∀ r sm, ReductionSpec r → SmallSpec sm → P r sm

structure Obligations where
  image : Image
  certificates : image.SpecCertificates
  cubeMinkowski : Literature.CubeMinkowski
  euclideanTransference : Literature.EuclideanTransference
  boxPeriodization : Literature.BoxPeriodization
  weakPrimeDensity : Nonempty Literature.WeakPrimeDensity
  millerRabinError : MillerRabinError
  reductionGeometry : ReductionSpec image.reduction
  smallCorrect : SmallSpec image.smallSolver
  gammaSpan : GammaSpan
  gammaWordsBound : GammaWordsBound
  reducedWordsBound : GammaWordsBound → ForReductions ReducedWordsBound
  nodeWordsBound : ForReductions fun r => GammaSpan → ReducedWordsBound r → NodeWordsBound r
  listWordsBound : ForReductions fun r => NodeWordsBound r → ListWordsBound r
  reportWordsBound : ForReductions fun r => ListWordsBound r → ReportWordsBound r
  reduceBasis : image.RefinesAtS certificates .reduceBasis
  exactSmall : image.RefinesAtS certificates .exactSmall
  adapters : image.ForSpecs fun r sm => ∀ site, image.Adapters r sm site
  parse : image.ForSpecs fun r sm => image.RefinesForS certificates r sm .parse
  parameters : image.ForSpecs fun r sm => image.RefinesForS certificates r sm .parameters
  candidate : image.ForSpecs fun r sm => image.RefinesForS certificates r sm .candidate
  prime : image.ForSpecs fun r sm => image.RefinesForS certificates r sm .prime
  gamma : image.ForSpecs fun r sm => GammaWordsBound → image.RefinesForS certificates r sm .gamma
  preprocess : image.ForSpecs fun r sm => GammaSpan → GammaWordsBound → ReducedWordsBound r →
    image.CallAt r sm .reduction → image.RefinesForS certificates r sm .preprocess
  grid : image.ForSpecs fun r sm => GammaSpan → GridGeometry r → ReducedWordsBound r → NodeWordsBound r →
    image.RefinesForS certificates r sm .grid
  leaf : image.ForSpecs fun r sm => GridGeometry r → NodeWordsBound r → image.CallAt r sm .leafLimit →
    image.RefinesForS certificates r sm .leaf
  merge : image.ForSpecs fun r sm => GridGeometry r → ListWordsBound r →
    image.CallAt r sm .mergeBudget → image.CallAt r sm .mergeLimit → image.RefinesForS certificates r sm .merge
  build : image.ForSpecs fun r sm => GridGeometry r → NodeWordsBound r → ListWordsBound r →
    image.CallAt r sm .offset → image.CallAt r sm .leaf → image.CallAt r sm .merge →
    image.RefinesForS certificates r sm .build
  terminal : image.ForSpecs fun r sm => GridGeometry r → ReportWordsBound r →
    image.CallAt r sm .reportBudget → image.CallAt r sm .reportUpdate → image.RefinesForS certificates r sm .terminal
  guard : image.ForSpecs fun r sm => image.RefinesForS certificates r sm .guard
  basic : image.ForSpecs fun r sm => GammaSpan → GridGeometry r → GammaWordsBound → ReducedWordsBound r →
    NodeWordsBound r → ListWordsBound r → ReportWordsBound r → image.CallAt r sm .prime → image.CallAt r sm .gamma →
    image.CallAt r sm .preprocess → image.CallAt r sm .root → image.CallAt r sm .firstTree →
    image.CallAt r sm .secondTree → image.CallAt r sm .terminal → image.RefinesForS certificates r sm .basic
  amplify : image.ForSpecs fun r sm => image.CallAt r sm .round → image.CallAt r sm .roundUpdate →
    image.RefinesForS certificates r sm .amplify
  dispatch : image.ForSpecs fun r sm => image.CallAt r sm .largeSolver → image.CallAt r sm .smallSolver →
    image.RefinesForS certificates r sm .dispatch
  write : image.ForSpecs fun r sm => image.RefinesForS certificates r sm .write
  quotientUniform : GridUniform
  leafMoments : ∀ (n : ℕ) (d : GridData n), 1 ≤ n → Admissible d →
    ∀ c ∈ Grid.grid n d.delta, MomentsAt d 0 c
  mergeMoments : Literature.BoxPeriodization → GridUniform → ∀ (n : ℕ) (d : GridData n), 1 ≤ n → Admissible d →
    ∀ k < treeDepth n, (∀ c ∈ Grid.grid n d.delta, MomentsAt d k c) →
      ∀ c ∈ Grid.grid n d.delta, MomentsAt d (k+1) c
  cappedTree : TreeComparison
  cover : ForReductions fun r => GridGeometry r → Covered r
  primeLoss : Nonempty Literature.WeakPrimeDensity → CompositeAcceptance →
    ForReductions fun r => LossAt r .prime image.cutoff.value
  superlatticeLoss : Literature.CubeMinkowski → Literature.EuclideanTransference → Literature.BoxPeriodization →
    GammaSpan → ForReductions fun r => LossAt r .superlattice image.cutoff.value
  midpointLoss : Literature.BoxPeriodization → ForReductions fun r =>
    GridGeometry r → GridUniform → LossAt r .midpoint image.cutoff.value
  extractionLoss : Literature.BoxPeriodization → ForReductions fun r =>
    GridGeometry r → TreeMoments → TreeComparison → LossAt r .extraction image.cutoff.value
  listLoss : ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison → InterruptionLoss r .list image.cutoff.value
  workLoss : ForReductions fun r => GridGeometry r → TreeMoments → TreeComparison → InterruptionLoss r .work image.cutoff.value
  finiteRandomLoss : ForReductions fun r => LossAt r .finiteRandom image.cutoff.value
  primeCost : ForReductions fun r => PhaseCost r .prime
  gammaCost : ForReductions fun r => PhaseCost r .gamma
  reductionCost : ReductionCost image.reduction
  gridCost : ForReductions fun r => ReducedWordsBound r → PhaseCost r .grid
  treeCost : ForReductions fun r => NodeWordsBound r → ListWordsBound r → PhaseCost r .tree
  terminalCost : ForReductions fun r => ReportWordsBound r → PhaseCost r .terminal
  smallCost : SmallCost image

/-- The only program parameter is the image supplied once by the witness. -/
def program (O : Obligations) : Program := compileWith ctl (lowered (O.image.source))

end LinftySVP.Layered.Main
