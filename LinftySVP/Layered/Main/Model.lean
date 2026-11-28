import Mathlib.Tactic.IrreducibleDef
import LinftySVP.Layered.Pilot.RejectModel
import LinftySVP.Algorithm.W06ScaleIterationWidth
import LinftySVP.Algorithm.Scales
import LinftySVP.Implementation.ClosureThresholdFormulas
import LinftySVP.Search.InternalWork
import LinftySVP.Search.Terminal
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Geometry.TargetMidpoints
import LinftySVP.Superlattice.GoodEvent
import LinftySVP.Implementation.GridConstruction
import LinftySVP.Main

/-! The counted, finite experiment of Algorithms 1 and 2. The lists in the
analysis transcript are ghost observations. The machines only return the value
projection. The two deterministic subroutines expose their selected outputs and operation counts. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured FasterSVP.GDD26
open scoped Classical BigOperators

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Candidate {n : ℕ} (B : RationalBasis n) := Amplification.Candidate B
abbrev Text := Named.Stmt (Fin 256)
def bank := Named.Allocation.fin 256
abbrev lowered (t : Text) := t.lower bank 0
abbrev ctl := bank.limit 0

/-- The implementation supplies one deterministic choice and its count.
Downstream mathematics quantifies over all choices satisfying the specification. -/
structure Reduction where
  select : {n : ℕ} → RationalBasis n → RationalBasis n
  cost : {n : ℕ} → RationalBasis n → ℕ

structure SmallSolution (cutoff : ℕ) where
  select : {n : ℕ} → (B : RationalBasis n) → ValidInput B → n < cutoff → Candidate B
  cost : {n : ℕ} → RationalBasis n → ℕ

namespace Model
abbrev Lcap := Implementation.ClosureThreshold.Lmax
abbrev Wcap := Implementation.ClosureThreshold.Wmax
abbrev attempts := Implementation.ClosureThreshold.attempts
abbrev overhead := Implementation.ClosureThreshold.price
/-- Contiguous packets may copy two capped occurrence lists on a tree/scale
boundary. This reservation includes one polynomial control fee on every exit. -/
def packetGlue (n S : ℕ) := overhead n S + (4*n+16)*Lcap n*overhead n S
def transferenceFactor (n : ℕ) := n
def reductionFactor (n : ℕ) := 2*(n+1)

def depthTestWith (n transfer reduction j : ℕ) : Prop :=
  (8*n^4*transfer*reduction : ℕ) ≤ (1 + 1/(n : ℚ)^3)*(20/19 : ℚ)^j

theorem depthWith_exists (n transfer reduction : ℕ) : ∃ j, depthTestWith n transfer reduction j := by
  let t := 8*n^4*transfer*reduction
  refine ⟨19*t,?_⟩
  have h := one_add_mul_le_pow (a := (1/19 : ℚ)) (by norm_num) (19*t)
  have v : (t : ℚ) ≤ (20/19 : ℚ)^(19*t) := by
    norm_num at h
    linarith
  exact v.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))

def depthWith (n transfer reduction : ℕ) := Nat.find (depthWith_exists n transfer reduction)
abbrev treeDepth (n : ℕ) := depthWith n (transferenceFactor n) (reductionFactor n)

theorem treeDepth_eq (n : ℕ) : treeDepth n = computedDepth n := by
  have eqv (j) : depthTestWith n (transferenceFactor n) (reductionFactor n) j ↔ depthTest n j := by
    unfold depthTestWith transferenceFactor reductionFactor depthTest
    push_cast
    ring_nf
  exact le_antisymm (Nat.find_min' _ ((eqv _).mpr (Nat.find_spec _)))
    (Nat.find_min' _ ((eqv _).mp (Nat.find_spec _)))

abbrev widths (n : ℕ) (ell : ℚ) :=
  (List.range (treeDepth n + 1)).map (rationalWidth n ell)
def fmaxWith (n transfer reduction : ℕ) (ell : ℚ) : ℚ :=
  4*(n : ℚ)^2*transfer*reduction*ell
def fmax (n : ℕ) := fmaxWith n (transferenceFactor n) (reductionFactor n)

theorem fmax_default (n : ℕ) (ell : ℚ) :
    fmax n ell = 4*(n : ℚ)^3*(2*(n+1))*ell := by
  simp only [fmax,fmaxWith,transferenceFactor,reductionFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

def ReductionSpec (r : Reduction) : Prop := ∀ {n} (A : RationalBasis n), ValidInput A →
  FasterSVP.GDD26.A4Math.GeometricPreprocOk A (r.select A)
    ((reductionFactor n : ℝ) * FasterSVP.GDD26.lambdaN A)

def SmallSpec {N} (sm : SmallSolution N) : Prop := ∀ {n} (B : RationalBasis n)
  (hb : ValidInput B) (h : n < N), IsShortestInfinity B (sm.select B hb h).val

def wordsQ (q : ℚ) : List ℤ := [q.num,q.den]
def wordsV {n} (v : Vec n) := (List.ofFn (fun i => wordsQ (v i))).flatten
def wordsB {n} (A : RationalBasis n) := (n : ℤ) :: (List.ofFn (fun i => wordsV (A i))).flatten

def rows (n : ℕ) : (m : ℕ) → List Bool → Option ((Fin m → Vec n) × List Bool)
  | 0, bs => some (Fin.elim0,bs)
  | m+1, bs => do
    let (qs,tail) ← decRats n bs
    let (rest,tail') ← rows n m tail
    return (Fin.cons (fun i => qs[i.val]?.getD 0) rest,tail')

def parseMatrix (n : ℕ) (bs : List Bool) : Option (RationalBasis n) := do
  let (r,s) ← decNat bs
  let (c,s) ← decNat s
  guard (r = n ∧ c = n)
  let (A,s) ← rows n n s
  guard s.isEmpty
  return A

def costed {α} (k : ℕ) (x : α) := Comp.pay k (Comp.pure x)
def mapC {α β} (f : α → β) (c : Comp α) := c.bind fun x => Comp.pure (f x)
@[simp] theorem value_mapC {α β} (f : α → β) (c : Comp α) :
    (mapC f c).value = c.value.map f := by simp [mapC,Comp.value_bind,PMF.map,Function.comp_def]

def parse (n : ℕ) (bs : List Bool) : Comp (List ℤ) :=
  costed (overhead n bs.length) (((parseMatrix n bs).map wordsB).getD [])

structure Parameters where
  depth : ℕ
  nodes : ℕ
  precision : ℕ
  intensity : ℕ
  scales : List ℚ

def parameters {n} (B : RationalBasis n) (hn : 1 ≤ n) : Parameters :=
  ⟨treeDepth n,Q n,h n,N n,scaleGrid B hn⟩

def configWords (p : Parameters) : List ℤ :=
  ([p.depth,p.nodes,p.precision,p.intensity,p.scales.length] : List ℤ) ++ p.scales.flatMap wordsQ

def configure {n} (B : RationalBasis n) (hn : 1 ≤ n) :=
  costed (overhead n (inputSize B)) (parameters B hn)

def column {n} (B : RationalBasis n) (hB : ValidInput B) (j : Fin n) : Candidate B :=
  ⟨fun i => B i j, ⟨fun i => if i = j then 1 else 0, by
    ext i; simp [Matrix.mulVec,dotProduct]⟩,
    (Matrix.linearIndependent_cols_of_det_ne_zero hB.2).ne_zero j⟩

def prefer {n} {B : RationalBasis n} (a b : Candidate B) : Candidate B :=
  Amplification.updateCandidate a (some b)

def initial {n} (B : RationalBasis n) (hB : ValidInput B) : Candidate B :=
  (List.finRange n).foldl (fun a j => prefer a (column B hB j))
    (column B hB ⟨0,hB.1⟩)

/-- Check the recovered coefficient vector by exact multiplication. -/
def checked {n} (B : RationalBasis n) (w : Vec n) : Option (Candidate B) :=
  let z := fun i => ⌊(rationalInverse B).mulVec w i⌋
  if ok : B.mulVec (fun i => (z i : ℚ)) = w ∧ w ≠ 0 then some ⟨w,⟨z,ok.1⟩,ok.2⟩ else none

def update {n} {B : RationalBasis n} (best : Candidate B) (w : Vec n) :=
  Amplification.updateCandidate best (checked B w)

inductive Stop | prime | basis | random | list | work deriving DecidableEq
abbrev Answer (α : Type) := Except Stop α

def andThen {α β} (x : Comp (Answer α)) (f : α → Comp (Answer β)) : Comp (Answer β) :=
  x.bind fun r => match r with
  | .error e => Comp.pure (.error e)
  | .ok a => f a

/-- Finite P2 sampler. Zero is its timeout tag and the digit d is returned as d+1. -/
def uniform (m s : ℕ) : Comp (Answer ℕ) :=
  mapC (fun z : ℤ => if 0 < z ∧ z.toNat-1 < m then .ok (z.toNat-1) else .error .random)
    (Pilot.CoordinateDraw.model (m,s))

def bernoulli (q : ℚ) (s : ℕ) : Comp (Answer Bool) :=
  andThen (uniform q.den s) fun k => costed 2 (.ok (decide (k < q.num.natAbs)))

/-- Strong probable-prime test for a base in [1,p-1]. All powers are modular. -/
def strongBase (p a : ℕ) : Bool :=
  let s := (p-1).factorization 2
  let d := (p-1)/2^s
  let x := (a : ZMod p)^d
  decide (x = 1) || (List.range s).any (fun j => decide (x^(2^j) = -1))

def mrRounds (n T : ℕ) := n+12+addressBits T
def primeTrials (n Y : ℕ) := ((n+h n+12)*(addressBits (2*Y)+1))^2

def testDraws (m s fee : ℕ) (test : ℕ → Bool) : ℕ → Comp (Answer Bool)
  | 0 => Comp.pure (.ok true)
  | r+1 => andThen (uniform m s) fun b => Comp.pay fee <|
      if test b then testDraws m s fee test r else Comp.pure (.ok false)

def testRounds (n S p : ℕ) := testDraws (p-1) (attempts n S) (overhead n S) (fun b => strongBase p (b+1))

def primeTest (n S p r : ℕ) : Comp (Answer Bool) :=
  if p = 2 then costed 1 (.ok true) else if p < 2 ∨ p % 2 = 0 then costed 2 (.ok false)
  else testRounds n S p r

def primeLoop (n S Y r : ℕ) : ℕ → Comp (Answer ℕ)
  | 0 => costed 1 (.error .prime)
  | k+1 => andThen (uniform (Y+1) (attempts n S)) fun a =>
      andThen (primeTest n S (Y+a) r) fun passed =>
        Comp.pay (overhead n S) (if passed then Comp.pure (.ok (Y+a)) else primeLoop n S Y r k)

def primeSearch {n} (B : RationalBasis n) (ell : ℚ) :=
  let Y := primeSearchLower B ell
  let T := primeTrials n Y
  primeLoop n (inputSize B) Y (mrRounds n T) T

/-- Counting statement on exactly the base set used by the finite sampler. -/
def MillerRabinError : Prop := ∀ p : ℕ, 2 < p → Odd p → ¬p.Prime →
  4*(Finset.univ.filter (fun b : Fin (p-1) => strongBase p (b.val+1))).card ≤ p-1

def CompositeAcceptance : Prop := ∀ n S Y r T : ℕ,
  (primeLoop n S Y r T).value.toOuterMeasure {o | ∃ p, o = .ok p ∧ ¬p.Prime} ≤
    (T : ENNReal) * ((4 : ENNReal)⁻¹)^r

def digit (radix x i : ℕ) := x / radix^i % radix

structure Gamma (n : ℕ) where
  p : ℕ
  u : Fin n → ℕ
  basis : RationalBasis n

/-- Normalize a nonzero coordinate to one modulo p. Replacing that column
of B by B times the normalized lift divided by p generates L + ℤ Bu/p. -/
def pivot {n} (u : Fin n → ℕ) := (List.finRange n).find? fun i => u i != 0

def gammaBasis {n} (B : RationalBasis n) (p : ℕ) (u : Fin n → ℕ) : RationalBasis n :=
  match pivot u with
  | none => B
  | some j =>
    let v := fun i => (((u i : ZMod p) * (u j : ZMod p)⁻¹).val : ℚ)
    fun i k => if k = j then B.mulVec v i / p else B i k

def gamma {n} (B : RationalBasis n) (p : ℕ) : Comp (Answer (Gamma n)) :=
  andThen (uniform (p^n-1) (attempts n (inputSize B))) fun x =>
    let u := fun i : Fin n => digit p (x+1) i.val
    costed (overhead n (inputSize B)) (.ok ⟨p,u,gammaBasis B p u⟩)

def reduced (r : Reduction) {n} (A : RationalBasis n) : Comp (Option (RationalBasis n)) :=
  if ValidInput A then costed (r.cost A) (some (r.select A)) else costed 1 none

def preprocess (k : Reduction) {n} (S : ℕ) (ell : ℚ) (g : Gamma n) : Comp (Answer (Gamma n)) :=
  (reduced k g.basis).bind fun r => costed (overhead n S) <| match r with
    | none => .error .basis
    | some A => if (Superlattice.exactColumnRadius A : ℚ) ≤ fmax n ell then
        .ok {g with basis := A} else .error .basis

def commonDen (qs : List ℚ) := qs.foldl (fun d q => Nat.lcm d q.den) 1
def entries {n} (A : RationalBasis n) := (List.ofFn fun i => List.ofFn (A i)).flatten

abbrev mesh {n} (B : RationalBasis n) (p : ℕ) (ell : ℚ) := Implementation.scheduledMesh B p ell

structure GridData (n : ℕ) where
  gamma : Gamma n
  ell : ℚ
  delta : ℚ

def reduceCoset {n} (A : RationalBasis n) (v : Vec n) : Vec n :=
  v - A.mulVec (fun i => (⌊(rationalInverse A).mulVec v i⌋ : ℤ))

/-- A multiple m with m·δℤⁿ ⊆ Γ. Reducing a uniform residue in this box
pushes uniform counting measure through a surjective finite group homomorphism. -/
def period {n} (d : GridData n) :=
  commonDen ((entries (rationalInverse d.gamma.basis)).map (· * d.delta))

def shift {n} (S : ℕ) (d : GridData n) : Comp (Answer (Vec n)) :=
  let m := period d
  andThen (uniform (m^n) (attempts n S)) fun x => costed (overhead n S)
    (.ok (reduceCoset d.gamma.basis (fun i => d.delta * digit m x i.val)))

def root {n} (B : RationalBasis n) (g : Gamma n) (ell : ℚ) :=
  let d : GridData n := ⟨g,ell,mesh B g.p ell⟩
  andThen (shift (inputSize B) d) fun z => costed (overhead n (inputSize B)) (.ok (d,z))

/-- Use the comparison equation to reason about a reservation without normalizing
its potentially exponential integer budget during conversion. -/
irreducible_def guardWork (left fee : ℕ) : Answer ℕ :=
  if fee ≤ left then .ok (left-fee) else .error .work
def guardList (len cap : ℕ) : Answer Unit :=
  if len < cap then .ok () else .error .list

def appendBelow {α} (cap : ℕ) (xs : List α) (v : α) : Answer (List α) := do
  let _ ← guardList xs.length cap
  return v :: xs

def appendEntry {n} (xs : List (Vec n)) (v : Vec n) := appendBelow (Lcap n) xs v

def proposals {n} (d : GridData n) : ℚ :=
  let R := rationalWidth n d.ell (treeDepth n)
  (N n : ℚ) * ((R+fmax n d.ell)/R)^n

def leafStep {n} (S : ℕ) (d : GridData n) (c : Vec n) (xs : List (Vec n)) :
    Comp (Answer (List (Vec n))) :=
  let R := rationalWidth n d.ell (treeDepth n)
  let b := ⌈(R+fmax n d.ell)/d.delta⌉
  andThen (uniform ((2*b).toNat^n) (attempts n S)) fun a =>
    let x : Vec n := fun i => d.delta * ((digit (2*b).toNat a i.val : ℤ)-b)
    let y := x - reduceCoset d.gamma.basis (x-c)
    Comp.pay (overhead n S) <| if y ∈ cube R then
      andThen (bernoulli (proposals d / (⌈proposals d⌉₊ : ℕ)) (attempts n S)) fun keep =>
        costed (overhead n S) (if keep then appendEntry xs y else .ok xs)
    else Comp.pure (.ok xs)

def leaf {n} (S : ℕ) (d : GridData n) (c : Vec n) : Comp (Answer (List (Vec n))) :=
  let step := fun _ acc => andThen acc (leafStep S d c)
  mapC (fun r => r.map List.reverse) (Nat.rec (costed 3 (.ok [])) step ⌈proposals d⌉₊)

def ternary {n} (R : ℚ) (x : Vec n) (i : Fin n) : Fin 3 :=
  if |x i| ≤ R/3 then 0 else if |x i| ≤ 2*R/3 then 1 else 2

def eligible {n} (R r : ℚ) (x y : Vec n) :=
  x-y ∈ cube r ∧ (fun i => (x i+y i)/2) ∈ midpointCube R

/-- Precharge the index construction and all query starts. Charge the bounded
per-report reservation before visiting the next ID, including its retention draw. -/
def mergeScanWith {n} (fee cap : ℕ) (draw : Comp (Answer Bool)) (R r : ℚ) :
    List (Vec n × Vec n) → ℕ → List (Vec n) → Comp (Answer (List (Vec n)))
  | [], _, xs => costed 3 (.ok xs.reverse)
  | (x,y)::ps, left, xs =>
    match guardWork left fee with
    | .error e => costed (fee+3) (.error e)
    | .ok rest => Comp.pay fee <| if eligible R r x y then
        andThen draw fun keep =>
          match (if keep then appendBelow cap xs (x-y) else .ok xs) with
          | .error e => Comp.pure (.error e)
          | .ok ys => mergeScanWith fee cap draw R r ps rest ys
      else mergeScanWith fee cap draw R r ps rest xs

def mergeScan {n} (S : ℕ) (R r : ℚ) := @mergeScanWith n (overhead n S) (Lcap n)
  (bernoulli (q n) (attempts n S)) R r

def reserved {α} (budget setup : ℕ) (body : ℕ → Comp (Answer α)) : Comp (Answer α) :=
  match guardWork budget setup with
  | .error e => costed 3 (.error e)
  | .ok left => Comp.pay setup (body left)

def merge {n} (S : ℕ) (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) : Comp (Answer (List (Vec n))) :=
  let R := rationalWidth n d.ell (j+1)
  let L := Moments.OccurrenceList.ofList xs
  let T := Moments.OccurrenceList.ofList ys
  let setup := (3^n + xs.length + ys.length + 1) * overhead n S
  reserved (Wcap n S) setup fun left =>
    let pairs := Search.InternalWork.candidatePairIds L T (ternary R)
    mergeScan S R (rationalWidth n d.ell j)
      (pairs.map (fun (ij : L.ID × T.ID) => (L.value ij.1,T.value ij.2))) left []

/-- Algorithm 1. Fuel counts remaining levels, each bind draws fresh private
randomness. Both child cosets use the very same offset. -/
def build {n} (S : ℕ) (d : GridData n) : ℕ → Vec n → Comp (Answer (List (Vec n)))
  | 0, c => Comp.pay (packetGlue n S) (leaf S d c)
  | k+1, c =>
    let j := treeDepth n - (k+1)
    Comp.pay (packetGlue n S) <| andThen (shift S d) fun a =>
      andThen (build S d k a) fun xs =>
        andThen (build S d k (reduceCoset d.gamma.basis (a-c))) fun ys =>
          merge S d j xs ys

def label {n} (B : RationalBasis n) (g : Gamma n) (z x : Vec n) : ℕ :=
  match pivot g.u with
  | none => 0
  | some j =>
    let a := ⌊(g.p : ℚ) * (rationalInverse B).mulVec (x-z) j⌋
    ((a : ZMod g.p) * (g.u j : ZMod g.p)⁻¹).val

def inside {n} (ell : ℚ) (x : Vec n) (i : Fin n) :=
  decide (-ell/2 ≤ x i ∧ x i < ell/2)

structure SearchResult {n} (B : RationalBasis n) where
  best : Candidate B
  stop : Option Stop

def terminalScan {n} {B : RationalBasis n} (fee : ℕ) :
    List (Vec n × Vec n) → ℕ → Candidate B → Comp (SearchResult B)
  | [], _, best => costed 3 ⟨best,none⟩
  | (x,y)::ps, left, best =>
    match guardWork left fee with
    | .error e => costed (2*fee+3) ⟨best,some e⟩
    | .ok rest => Comp.pay (2*fee) (terminalScan fee ps rest (update best (x-y)))

/-- Groups in sort order. For light groups reserve their cross tests, for
heavy groups reserve the binary table and query starts. Reports stream, so an
interruption keeps the incumbent produced by the already visited groups. -/
def terminalWith {n} {B : RationalBasis n} (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (best : Candidate B) : Comp (SearchResult B) :=
  let L := Moments.OccurrenceList.ofList xs
  let R := Moments.OccurrenceList.ofList ys
  let H := Search.Terminal.threshold n
  let groups := Search.Terminal.labelGroups L R (label B d.gamma z)
  let start := (1 + xs.length + ys.length) * fee
  let visit := fun (acc : Comp (SearchResult B × ℕ)) g => acc.bind fun (v,left) =>
    if v.stop.isSome then Comp.pure (v,left) else
    let l := (Search.Terminal.leftIds g).length
    let r := (Search.Terminal.rightIds g).length
    let setup := (if l+r ≤ H then 1+l*r else 1+2^n+l+r) * fee
    match guardWork left setup with
    | .error e => costed 3 (⟨v.best,some e⟩,0)
    | .ok rem =>
      let pairs := Search.Terminal.groupReports L R (inside d.ell) H g
      let vals := pairs.map (fun ij => (L.value ij.1,R.value ij.2))
      Comp.pay setup (mapC (fun out => (out,rem - pairs.length * fee))
        (terminalScan fee vals rem v.best))
  match guardWork work start with
  | .error e => costed 3 ⟨best,some e⟩
  | .ok rem => Comp.pay start (mapC Prod.fst (groups.foldl visit (Comp.pure (⟨best,none⟩,rem))))

def terminal {n} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (best : Candidate B) :=
  terminalWith (overhead n (inputSize B)) (Wcap n (inputSize B)) d z xs ys best

/-- Ghost information from the scale actually visited. No test of shortestness,
box variance or midpoint mass controls the executable. -/
structure Visit (n : ℕ) where
  ell : ℚ
  stop : Option Stop := none
  tested : Option ℕ := none
  draw : Option (Gamma n) := none
  rooted : Option (GridData n × Vec n) := none
  trees : Option (List (Vec n) × List (Vec n)) := none

def trial (k : Reduction) {n} {B : RationalBasis n} (ell : ℚ) (best : Candidate B) :
    Comp (Candidate B × Visit n) :=
  let start : Visit n := {ell := ell}
  let stop := fun (a : Visit n) (e : Stop) => Comp.pure (best,{a with stop := some e})
  (primeSearch B ell).bind fun
    | .error e => stop start e
    | .ok p => (gamma B p).bind fun
      | .error e => stop {start with tested := some p} e
      | .ok g =>
        let atGamma := {start with tested := some p, draw := some g}
        (preprocess k (inputSize B) ell g).bind fun
          | .error e => stop atGamma e
          | .ok g' => (root B g' ell).bind fun
            | .error e => stop atGamma e
            | .ok (d,z) =>
              let atRoot := {atGamma with rooted := some (d,z)}
              (build (inputSize B) d (treeDepth n) z).bind fun
                | .error e => stop atRoot e
                | .ok xs => (build (inputSize B) d (treeDepth n) z).bind fun
                  | .error e => stop atRoot e
                  | .ok ys => mapC (fun (out : SearchResult B) =>
                      (out.best,{atRoot with stop := out.stop,trees := some (xs,ys)}))
                      (terminal d z xs ys best)

structure BasicResult {n} (B : RationalBasis n) where
  best : Candidate B
  visits : List (Visit n)

def basic (k : Reduction) {n} (B : RationalBasis n) (hB : ValidInput B) : Comp (BasicResult B) :=
  (scaleGrid B hB.1).foldl (fun (acc : Comp (BasicResult B)) ell => acc.bind fun st =>
    Comp.pay (packetGlue n (inputSize B)) (mapC (fun (b,v) => ⟨b,v :: st.visits⟩)
      (trial k ell st.best))) (Comp.pure ⟨initial B hB,[]⟩)

def chosenScale {n} (B : RationalBasis n) (hb : ValidInput B) :=
  (scaleGrid_coverage B hb.1 hb.2).choose
def target {n} (B : RationalBasis n) (hb : ValidInput B) :=
  (exists_isShortestInfinity B hb.1 hb.2).choose

def badGamma {n} (B : RationalBasis n) (ell : ℚ) (g : Gamma n) : Prop :=
  ∃ r ∈ ell :: widths n ell, (2 : ℝ)^(-(h n : ℤ)) <
    Superlattice.GoodEvent.sampledTheta B g.p r (fun i => (g.u i : ZMod g.p))

def fewMidpoints {n} (d : GridData n) (z v : Vec n) : Prop :=
  let J := ((Geometry.targetPoints d.delta d.ell v).filter
    (fun x => x.val-z ∈ lattice d.gamma.basis)).card
  (J : ℚ) < d.ell^n / (4 * |d.gamma.basis.det|)

def missedPair {n} (ell : ℚ) (v : Vec n) (xs ys : List (Vec n)) : Prop :=
  ¬ ∃ x ∈ xs, ∃ y ∈ ys, x-y = v ∧ Geometry.targetCompatible ell x y

def badVisit {n} (B : RationalBasis n) (v : Vec n) (a : Visit n) :
    LinftySVP.Main.FailureSource → Prop
  | .prime => a.stop = some .prime ∨ ∃ p ∈ a.tested, ¬p.Prime
  | .superlattice => (∀ p ∈ a.tested, p.Prime) ∧ (a.stop = some .basis ∨ ∃ g ∈ a.draw, badGamma B a.ell g)
  | .midpoint => (∀ p ∈ a.tested, p.Prime) ∧ (∀ g ∈ a.draw, ¬badGamma B a.ell g) ∧
      ∃ dz ∈ a.rooted, fewMidpoints dz.1 dz.2 v
  | .extraction => (∀ p ∈ a.tested, p.Prime) ∧ a.stop = none ∧ (∀ g ∈ a.draw, ¬badGamma B a.ell g) ∧
      (∀ dz ∈ a.rooted, ¬fewMidpoints dz.1 dz.2 v) ∧
      ∃ ls ∈ a.trees, missedPair a.ell v ls.1 ls.2
  | .resource => (∀ p ∈ a.tested, p.Prime) ∧ (∀ g ∈ a.draw, ¬badGamma B a.ell g) ∧
      (a.stop = some .list ∨ a.stop = some .work)
  | .finiteRandom => a.stop = some .random

def bad {n} (B : RationalBasis n) (hb : ValidInput B) (i : LinftySVP.Main.FailureSource) :
    Set (BasicResult B) := {s | ∃ a ∈ s.visits, a.ell = chosenScale B hb ∧ badVisit B (target B hb) a i}

def good {n} (B : RationalBasis n) : Set (BasicResult B) := {s | IsShortestInfinity B s.best.val}

/-- Independent fresh basic runs, carried incumbent, exact repetition count. -/
def repeatBasic (k : Reduction) {n} (B : RationalBasis n) (hb : ValidInput B) :
    ℕ → Comp (Candidate B)
  | 0 => Comp.pure (initial B hb)
  | r+1 => (repeatBasic k B hb r).bind fun best =>
      (basic k B hb).bind fun o => costed (2*overhead n (inputSize B)) (prefer best o.best)

def amplified (k : Reduction) {n} (B : RationalBasis n) (hb : ValidInput B) :=
  repeatBasic k B hb (Amplification.repetitions n)

def small {N} (k : SmallSolution N) {n} (B : RationalBasis n) (hb : ValidInput B) (domain : n < N) : Comp (Candidate B) :=
  costed (k.cost B) (k.select B hb domain)

def solve (red : Reduction) {N} (sm : SmallSolution N) {n} (B : RationalBasis n) (hb : ValidInput B) :=
  Comp.pay (overhead n (inputSize B)) <|
    if h : n < N then small sm B hb h else amplified red B hb

/-- The unrestricted reference uses fresh exact uniform digits. Its counters
are unnecessary for the moment comparison. No implementation executes this law. -/
def idealIndex : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | m+1 => (Grid.uniformPMF (Fin (m+1))).map Fin.val

def idealCoin (q : ℚ) := (idealIndex q.den).map (fun x => decide (x < q.num.natAbs))

def idealShift {n} (d : GridData n) : PMF (Vec n) :=
  let m := period d
  (idealIndex (m^n)).map fun x => reduceCoset d.gamma.basis (fun i => d.delta * digit m x i.val)

def idealLeaf {n} (d : GridData n) (c : Vec n) : PMF (List (Vec n)) :=
  let R := rationalWidth n d.ell (treeDepth n)
  let b := ⌈(R+fmax n d.ell)/d.delta⌉
  let count := ⌈proposals d⌉₊
  let one := (idealIndex ((2*b).toNat^n)).bind fun a =>
    let x : Vec n := fun i => d.delta * ((digit (2*b).toNat a i.val : ℤ)-b)
    let y := x - reduceCoset d.gamma.basis (x-c)
    if y ∈ cube R then (idealCoin (proposals d/count)).map (fun keep => if keep then some y else none)
    else PMF.pure none
  Nat.rec (PMF.pure []) (fun _ prev => prev.bind fun xs => one.map fun o => xs ++ o.toList) count

def idealMerge {n} (d : GridData n) (j : ℕ) (xs ys : List (Vec n)) : PMF (List (Vec n)) :=
  let R := rationalWidth n d.ell (j+1)
  let L := Moments.OccurrenceList.ofList xs
  let T := Moments.OccurrenceList.ofList ys
  (Search.InternalWork.candidatePairIds L T (ternary R)).foldl (fun acc ij =>
    let x := L.value ij.1
    let y := T.value ij.2
    if eligible R (rationalWidth n d.ell j) x y then acc.bind fun zs =>
      (idealCoin (q n)).map fun keep => if keep then zs ++ [x-y] else zs
    else acc) (PMF.pure [])

def idealBuild {n} (d : GridData n) : ℕ → Vec n → PMF (List (Vec n))
  | 0, c => idealLeaf d c
  | k+1, c => (idealShift d).bind fun a => (idealBuild d k a).bind fun xs =>
      (idealBuild d k (reduceCoset d.gamma.basis (a-c))).bind fun ys =>
        idealMerge d (treeDepth n-(k+1)) xs ys

@[simp] theorem costed_value {α} (k : ℕ) (v : α) : (costed k v).value = PMF.pure v := by simp [costed]

theorem andThen_ok {α β} {c : Comp (Answer α)} {f : α → Comp (Answer β)} {v : β}
    (h : Except.ok v ∈ (andThen c f).value.support) :
    ∃ x, Except.ok x ∈ c.value.support ∧ Except.ok v ∈ (f x).value.support := by
  rw [andThen,Comp.value_bind] at h
  obtain ⟨e,he,hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  cases e with
  | error e => simp at hr
  | ok x => exact ⟨x,he,hr⟩

private theorem append_length {α cap} {xs ys : List α} {v} (h : appendBelow cap xs v = .ok ys) :
    ys.length ≤ cap := by
  unfold appendBelow guardList at h
  split at h
  · cases h; simp only [List.length_cons]; omega
  · cases h

private theorem leafStep_length {n S} {d : GridData n} {c xs ys}
    (hi : xs.length ≤ Lcap n) (hy : Except.ok ys ∈ (leafStep S d c xs).value.support) : ys.length ≤ Lcap n := by
  obtain ⟨v,_,hv⟩ := andThen_ok hy
  rw [Comp.value_pay] at hv
  split at hv
  · obtain ⟨keep,_,hk⟩ := andThen_ok hv
    simp only [costed_value,PMF.mem_support_pure_iff] at hk
    cases keep
    · cases hk; exact hi
    · exact append_length hk.symm
  · simp only [Comp.value_pure,PMF.mem_support_pure_iff,Except.ok.injEq] at hv
    simpa [hv] using hi

theorem leaf_length {n S} {d : GridData n} {c xs}
    (h : Except.ok xs ∈ (leaf S d c).value.support) : xs.length ≤ Lcap n := by
  unfold leaf at h
  rw [value_mapC] at h
  obtain ⟨o,ho,eqn⟩ := (PMF.mem_support_map_iff ..).mp h
  clear h
  cases o with
  | error e => contradiction
  | ok ys =>
    cases eqn
    simp only [List.length_reverse]
    generalize ⌈proposals d⌉₊ = m at ho
    induction m generalizing ys with
    | zero => simp at ho; subst ys; simp
    | succ m ih =>
      obtain ⟨v,hv,hy⟩ := andThen_ok ho
      exact leafStep_length (ih _ hv) hy

private theorem scan_list_length {n} (fee cap : ℕ) (draw : Comp (Answer Bool)) (R r : ℚ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (xs ys : List (Vec n)) (hi : xs.length ≤ cap)
    (hy : Except.ok ys ∈ (mergeScanWith fee cap draw R r ps left xs).value.support) : ys.length ≤ cap := by
  induction ps generalizing left xs with
  | nil =>
    simp only [mergeScanWith,costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at hy
    simpa [hy] using hi
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    cases hw : guardWork left fee with
    | error e => simp [mergeScanWith,hw] at hy
    | ok rest =>
      simp only [mergeScanWith,hw,Comp.value_pay] at hy
      by_cases hxy : eligible R r x y
      · rw [ite_eq_left hxy] at hy
        obtain ⟨keep,_,hk⟩ := andThen_ok hy
        cases keep with
        | false => exact ih rest xs hi hk
        | true =>
          cases added : appendBelow cap xs (x-y) with
          | error e => simp [added] at hk
          | ok zs => simp only [ite_true,added] at hk; exact ih _ _ (append_length added) hk
      · rw [ite_eq_right hxy] at hy; exact ih _ _ hi hy

private theorem reserved_ok {α} {body : ℕ → Comp (Answer α)} {budget setup v}
    (h : Except.ok v ∈ (reserved budget setup body).value.support) : ∃ left, Except.ok v ∈ (body left).value.support := by
  unfold reserved at h
  cases eqn : guardWork budget setup with
  | error e => simp [eqn] at h
  | ok left => exact ⟨left,by simpa [eqn] using h⟩

theorem merge_length {n S} {d : GridData n} {j x y xs}
    (hr : Except.ok xs ∈ (merge S d j x y).value.support) : xs.length ≤ Lcap n := by
  unfold merge at hr
  obtain ⟨left,h⟩ := reserved_ok hr
  exact scan_list_length (overhead n S) (Lcap n) _ _ _ _ left [] xs (Nat.zero_le _) h

theorem build_length {n} (S : ℕ) (d : GridData n) (k : ℕ) (c : Vec n) (xs)
    (h : Except.ok xs ∈ (build S d k c).value.support) : xs.length ≤ Lcap n := by
  cases k with
  | zero => rw [build,Comp.value_pay] at h; exact leaf_length h
  | succ k =>
    rw [build,Comp.value_pay] at h
    obtain ⟨_,_,h⟩ := andThen_ok h
    obtain ⟨_,_,h⟩ := andThen_ok h
    obtain ⟨_,_,h⟩ := andThen_ok h
    exact merge_length h

theorem uniform_lt {m s x} (h : Except.ok x ∈ (uniform m s).value.support) : x < m := by
  rw [uniform,value_mapC] at h
  obtain ⟨z,_,hz⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  split at hz
  · cases hz; exact (by assumption : 0 < z ∧ z.toNat-1 < m).2
  · contradiction

theorem primeLoop_range (n S Y r k p : ℕ) (h : Except.ok p ∈ (primeLoop n S Y r k).value.support) :
    Y ≤ p ∧ p ≤ 2*Y := by
  induction k with
  | zero => simp [primeLoop] at h
  | succ k ih =>
    obtain ⟨a,ha,hb⟩ := andThen_ok h
    obtain ⟨passed,_,hc⟩ := andThen_ok hb
    rw [Comp.value_pay] at hc
    cases passed with
    | false => exact ih hc
    | true =>
      have hap := uniform_lt ha
      simp only [ite_true,Comp.value_pure,PMF.mem_support_pure_iff,Except.ok.injEq] at hc
      omega

theorem gamma_prime_tag {n} {B : RationalBasis n} {p} {g : Gamma n}
    (hg : Except.ok g ∈ (gamma B p).value.support) : g.p = p := by
  obtain ⟨x,_,hx⟩ := andThen_ok hg
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at hx
  exact congrArg Gamma.p hx

theorem gamma_digits {n} {B : RationalBasis n} {p} {g : Gamma n} (hp : 0 < p)
    (hg : Except.ok g ∈ (gamma B p).value.support) (i : Fin n) : g.u i < p := by
  obtain ⟨_,_,h⟩ := andThen_ok hg
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at h
  rw [h]; exact Nat.mod_lt _ hp

theorem reduced_return {n} {k : Reduction} {S ell} {g g' : Gamma n}
    (h : Except.ok g' ∈ (preprocess k S ell g).value.support) :
    ∃ A, some A ∈ (reduced k g.basis).value.support ∧ g' = {g with basis := A} ∧
      (Superlattice.exactColumnRadius A : ℚ) ≤ fmax n ell := by
  rw [preprocess,Comp.value_bind] at h
  obtain ⟨r,hr,hg⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  cases r with
  | none => simp at hg
  | some A =>
    simp only [costed_value,PMF.mem_support_pure_iff] at hg
    split at hg
    · exact ⟨A,hr,Except.ok.inj hg,by assumption⟩
    · cases hg

theorem root_return {n} {B : RationalBasis n} {g : Gamma n} {ell} {d : GridData n} {z : Vec n}
    (h : Except.ok (d,z) ∈ (root B g ell).value.support) :
    d = ⟨g,ell,mesh B g.p ell⟩ ∧ Except.ok z ∈ (shift (inputSize B) d).value.support := by
  obtain ⟨v,hv,hr⟩ := andThen_ok h
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq,Prod.mk.injEq] at hr
  exact ⟨hr.1,hr.1.symm ▸ hr.2.symm ▸ hv⟩

theorem shift_grid {n} {d : GridData n} {S z}
    (lattice_grid : latticeSubgroup d.gamma.basis ≤ Grid.grid n d.delta)
    (hz : Except.ok z ∈ (shift S d).value.support) : z ∈ Grid.grid n d.delta := by
  obtain ⟨x,_,hx⟩ := andThen_ok hz
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at hx
  rw [hx]
  exact (Grid.grid n d.delta).sub_mem (fun i => ⟨(digit (period d) x i.val : ℤ),by simp⟩)
    (lattice_grid ⟨_,rfl⟩)

theorem initial_column {n} (B : RationalBasis n) (hb : ValidInput B) :
    ∃ j, initial B hb = column B hb j := by
  have aux (js : List (Fin n)) (a : Candidate B) (ha : ∃ j, a = column B hb j) :
      ∃ j, js.foldl (fun x j => prefer x (column B hb j)) a = column B hb j := by
    induction js generalizing a with
    | nil => exact ha
    | cons j js ih =>
      apply ih
      by_cases h : infNorm (column B hb j).val < infNorm a.val
      · exact ⟨j,Subtype.ext (ite_eq_left h)⟩
      · obtain ⟨k,hk⟩ := ha
        exact ⟨k,(Subtype.ext (ite_eq_right h)).trans hk⟩
  exact aux _ _ ⟨_,rfl⟩

theorem initial_min {n} (B : RationalBasis n) (hb : ValidInput B) (j : Fin n) :
    infNorm (initial B hb).val ≤ infNorm (column B hb j).val := by
  let scan := fun (a : Candidate B) i => prefer a (column B hb i)
  have aux (js : List (Fin n)) (a : Candidate B) :
      infNorm (js.foldl scan a).val ≤ infNorm a.val ∧
      ∀ i ∈ js, infNorm (js.foldl scan a).val ≤ infNorm (column B hb i).val := by
    induction js generalizing a with
    | nil => exact ⟨le_rfl,by simp⟩
    | cons i js ih =>
      have h := ih (scan a i)
      have u := Amplification.better_norm_le a.val (column B hb i).val
      exact ⟨h.1.trans u.1,fun j hj => (List.mem_cons.mp hj).elim
        (fun e => e ▸ h.1.trans u.2) (h.2 j)⟩
  exact (aux (List.finRange n) _).2 j (by simp)

theorem checked_candidate {n} (B : RationalBasis n) (hb : ValidInput B) (v : Candidate B) :
    checked B v.val = some v := by
  obtain ⟨w,hw,hn⟩ := v
  obtain ⟨z,rfl⟩ := (mem_lattice_iff B w).mp hw
  simp only [checked,inverse_mul_latticeMap B hb.2,Int.floor_intCast]
  rw [dite_eq_left ⟨rfl,hn⟩]

private def AllValues {α} (c : Comp α) (P : α → Prop) := ∀ v ∈ c.value.support, P v
private theorem all_pure {α} (v : α) {P : α → Prop} (h : P v) : AllValues (Comp.pure v) P := by
  simpa [AllValues] using h
private theorem all_pay {α} (fee : ℕ) {c : Comp α} {P : α → Prop} (h : AllValues c P) :
    AllValues (Comp.pay fee c) P := by simpa only [AllValues,Comp.value_pay] using h
private theorem all_map {α β} (f : α → β) {c : Comp α} {P : β → Prop}
    (h : ∀ v ∈ c.value.support, P (f v)) : AllValues (mapC f c) P := by
  intro y hy
  rw [value_mapC] at hy
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact h x hx
private theorem all_bind {α β} {c : Comp α} {f : α → Comp β} {P : β → Prop}
    (h : ∀ v ∈ c.value.support, AllValues (f v) P) : AllValues (c.bind f) P := by
  intro y hy
  rw [Comp.value_bind] at hy
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
  exact h x hx y hy
private theorem all_fold {α β} (step : Comp α → β → Comp α) (xs : List β) (start : Comp α)
    (P : α → Prop) (hs : AllValues start P) (h : ∀ acc, AllValues acc P → ∀ i, AllValues (step acc i) P) :
    AllValues (xs.foldl step start) P := by
  induction xs generalizing start with
  | nil => exact hs
  | cons x xs ih => exact ih _ (h start hs x)

theorem update_norm {n} {B : RationalBasis n} (b : Candidate B) (w : Vec n) :
    infNorm (update b w).val ≤ infNorm b.val := by
  unfold update
  cases checked B w with
  | none => exact le_rfl
  | some v => exact (Amplification.better_norm_le b.val v.val).1

private theorem scan_norm {n} {B : RationalBasis n} (fee : ℕ) (ps : List (Vec n × Vec n))
    (left : ℕ) (b : Candidate B) :
    AllValues (terminalScan fee ps left b) (fun v => infNorm v.best.val ≤ infNorm b.val) := by
  induction ps generalizing left b with
  | nil => exact all_pay _ (all_pure _ le_rfl)
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    rw [terminalScan]
    cases guardWork left fee with
    | error e => exact all_pay _ (all_pure _ le_rfl)
    | ok rest => exact all_pay _ (fun out ho => (ih rest (update b (x-y)) out ho).trans (update_norm b _))

private theorem terminalWith_norm {n} {B : RationalBasis n} (fee work : ℕ) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (b : Candidate B) :
    AllValues (terminalWith fee work d z xs ys b) (fun v => infNorm v.best.val ≤ infNorm b.val) := by
  unfold terminalWith
  dsimp only
  split
  · exact all_pay _ (all_pure _ le_rfl)
  · apply all_pay
    apply all_map
    change AllValues _ (fun v : SearchResult B × ℕ => infNorm v.1.best.val ≤ infNorm b.val)
    apply all_fold
    · exact all_pure _ le_rfl
    intro acc prior group
    apply all_bind
    rintro ⟨v,left⟩ hv
    have h := prior _ hv
    dsimp only
    split
    · exact all_pure _ h
    · split
      · exact all_pay _ (all_pure _ h)
      · apply all_pay
        apply all_map
        exact fun t ht => (scan_norm _ _ _ _ t ht).trans h

private theorem terminal_norm_transport {n} {B : RationalBasis n} (t : Comp (SearchResult B))
    (fee work : ℕ) (d : GridData n) (z : Vec n) (xs ys : List (Vec n)) (b : Candidate B)
    (eqn : t = terminalWith fee work d z xs ys b) : AllValues t (fun v => infNorm v.best.val ≤ infNorm b.val) :=
  eqn.symm ▸ terminalWith_norm fee work d z xs ys b

theorem terminal_norm {n} {B : RationalBasis n} (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (b : Candidate B) :
    ∀ out ∈ (terminal d z xs ys b).value.support, infNorm out.best.val ≤ infNorm b.val :=
  terminal_norm_transport (terminal d z xs ys b) (overhead n (inputSize B)) (Wcap n (inputSize B))
    d z xs ys b rfl

private theorem all_answer {α β} {c : Comp (Answer α)} {f : Answer α → Comp β} {P : β → Prop}
    (fail : ∀ e, AllValues (f (.error e)) P) (ok : ∀ v, AllValues (f (.ok v)) P) : AllValues (c.bind f) P :=
  all_bind (fun x _ => match x with | .error e => fail e | .ok v => ok v)

theorem trial_norm (r : Reduction) {n} {B : RationalBasis n} (ell : ℚ) (b : Candidate B)
    (v : Candidate B × Visit n) (hv : v ∈ (trial r ell b).value.support) : infNorm v.1.val ≤ infNorm b.val := by
  suffices h : AllValues (trial r ell b) (fun x => infNorm x.1.val ≤ infNorm b.val) from h v hv
  unfold trial
  apply all_answer
  · intro _; exact all_pure _ le_rfl
  intro p
  apply all_answer
  · intro _; exact all_pure _ le_rfl
  intro g
  apply all_answer
  · intro _; exact all_pure _ le_rfl
  intro g'
  apply all_answer
  · intro _; exact all_pure _ le_rfl
  rintro ⟨d,z⟩
  apply all_answer
  · intro _; exact all_pure _ le_rfl
  intro xs
  apply all_answer
  · intro _; exact all_pure _ le_rfl
  intro ys
  apply all_map
  exact fun t ht => terminal_norm d z xs ys b t ht

theorem basic_norm (r : Reduction) {n} (B : RationalBasis n) (hb : ValidInput B)
    (v : BasicResult B) (hv : v ∈ (basic r B hb).value.support) : infNorm v.best.val ≤ infNorm (initial B hb).val := by
  suffices h : AllValues (basic r B hb) (fun x => infNorm x.best.val ≤ infNorm (initial B hb).val) from h v hv
  unfold basic
  apply all_fold
  · exact all_pure _ le_rfl
  intro acc prior ell
  apply all_bind
  intro st hs
  apply all_pay
  apply all_map
  exact fun v hv => (trial_norm r ell st.best v hv).trans (prior st hs)

/-- Upper bound on the incumbent along the repeated model; it does not inspect
the code or assume a successful basic trial. -/
theorem repeated_norm (r : Reduction) {n} (B : RationalBasis n) (hb : ValidInput B)
    (t : ℕ) (v : Candidate B) (hv : v ∈ (repeatBasic r B hb t).value.support) :
    infNorm v.val ≤ infNorm (initial B hb).val := by
  induction t generalizing v with
  | zero =>
    simp only [repeatBasic,Comp.value_pure,PMF.mem_support_pure_iff] at hv
    rw [hv]
  | succ t ih =>
    rw [repeatBasic,Comp.value_bind] at hv
    obtain ⟨b,hb',hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
    rw [Comp.value_bind] at hv
    obtain ⟨o,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
    simp only [costed_value,PMF.mem_support_pure_iff] at hv
    subst v
    exact (Amplification.better_norm_le b.val o.best.val).1.trans (ih b hb')

theorem solve_norm (r : Reduction) {N} (sm : SmallSolution N) (hs : SmallSpec sm)
    {n} (B : RationalBasis n) (hb : ValidInput B) (v : Candidate B)
    (hv : v ∈ (solve r sm B hb).value.support) : infNorm v.val ≤ infNorm (initial B hb).val := by
  rw [solve,Comp.value_pay] at hv
  split at hv
  · rename_i hn
    simp only [small,costed_value,PMF.mem_support_pure_iff] at hv
    subst v
    exact (hs B hb hn).2.2 _ (initial B hb).property.1 (initial B hb).property.2
  · exact repeated_norm r B hb _ v hv

theorem incumbent_encoding {n} (B : RationalBasis n) (hb : ValidInput B) (v : Candidate B)
    (h : infNorm v.val ≤ infNorm (initial B hb).val) :
    (encVec v.val).length ≤ n*(6*inputSize B+7) :=
  W06ScaleIterationWidth.length B hb v.val v.property.1
    (h.trans (initial_min B hb ⟨0,hb.1⟩))

theorem solve_encoding (r : Reduction) {N} (sm : SmallSolution N) (hs : SmallSpec sm)
    {n} (B : RationalBasis n) (hb : ValidInput B) (v : Candidate B)
    (hv : v ∈ (solve r sm B hb).value.support) : (encVec v.val).length ≤ n*(6*inputSize B+7) :=
  incumbent_encoding B hb v (solve_norm r sm hs B hb v hv)

open scoped ENNReal

private theorem uniform_value_fin (m s : ℕ) (hm : 0 < m) :
    (uniform m s).value = (Random.boundedUniform m s).map
      (fun o => match o with | none => .error .random | some b => .ok b.val) := by
  rw [uniform,value_mapC,Pilot.CoordinateDraw.model_value _ _ hm,PMF.map_comp]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some b => simp [Pilot.CoordinateDraw.tag,b.isLt]

private theorem base_mass_le (m s : ℕ) (hm : 0 < m) (b : Fin m) :
    Random.boundedUniform m s (some b) ≤ (m : ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_le_toReal ((Random.boundedUniform m s).apply_ne_top (some b)) (ENNReal.inv_ne_top.mpr (by exact_mod_cast hm.ne'))).mp
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [Random.boundedUniform,FasterSVP.GDD26.cappedReject_some_mass m _ s hm
    (FasterSVP.GDD26.rejection_bit_range m hm).1 b]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ ENNReal.toReal_nonneg)

private theorem quarter_of_card {k m : ℕ} (hm : 0 < m) (hc : 4*k ≤ m) :
    (k : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by simp)
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hm.ne'))) (by norm_num)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  norm_num
  field_simp
  exact_mod_cast (by omega : k*4 ≤ m)

private theorem round_mass (m s fee : ℕ) (hm : 0 < m) (test : ℕ → Bool)
    (again : Comp (Answer Bool)) :
    (andThen (uniform m s) (fun b => Comp.pay fee
      (if test b then again else Comp.pure (.ok false)))).value (.ok true) =
    ∑ i ∈ (Finset.univ.filter (fun i : Fin m => test i.val)),
      Random.boundedUniform m s (some i) * again.value (.ok true) := by
  rw [andThen,Comp.value_bind,uniform_value_fin _ _ hm,PMF.bind_map,
    PMF.bind_apply,tsum_fintype,Fintype.sum_option]
  simp [Comp.value_pay,PMF.pure_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : test i.val = true <;> simp [hi,PMF.pure_apply]

private theorem draws_error (m s fee : ℕ) (hm : 0 < m) (test : ℕ → Bool)
    (hc : 4*(Finset.univ.filter (fun i : Fin m => test i.val)).card ≤ m) (r : ℕ) :
    (testDraws m s fee test r).value (.ok true) ≤ ((4 : ℝ≥0∞)⁻¹)^r := by
  let A : Finset (Fin m) := Finset.univ.filter (fun i => test i.val)
  have fourth := quarter_of_card hm hc
  induction r with
  | zero => simp [testDraws, PMF.pure_apply]
  | succ r ih =>
    rw [testDraws,round_mass _ _ _ hm]
    calc
      _ ≤ ∑ _i ∈ A, (m : ℝ≥0∞)⁻¹ * ((4 : ℝ≥0∞)⁻¹)^r :=
        Finset.sum_le_sum fun i _ => mul_le_mul' (base_mass_le _ _ hm i) ih
      _ = ((A.card : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) * ((4 : ℝ≥0∞)⁻¹)^r := by simp [mul_assoc]
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right fourth (by positivity)

private theorem primeTest_error (he : MillerRabinError) (n S p r : ℕ) (hp : ¬p.Prime) :
    (primeTest n S p r).value.toOuterMeasure {Except.ok true} ≤ ((4 : ℝ≥0∞)⁻¹)^r := by
  rw [PMF.toOuterMeasure_apply_singleton,primeTest]
  split_ifs with h₂ even
  · exact (hp (h₂ ▸ Nat.prime_two)).elim
  · simp [PMF.pure_apply]
  · exact draws_error _ _ _ (by omega) _ (he p (by omega) (Nat.odd_iff.mpr (by omega)) hp) r

theorem compositeAcceptance_of_card (he : MillerRabinError) : CompositeAcceptance := by
  intro n S Y r T
  let E : Set (Answer ℕ) := {o | ∃ p, o = .ok p ∧ ¬p.Prime}
  let q := ((4 : ℝ≥0∞)⁻¹)^r
  induction T with
  | zero => simp [primeLoop,PMF.toOuterMeasure_pure_apply]
  | succ T ih =>
    change (andThen _ _).value.toOuterMeasure E ≤ _
    rw [Nat.cast_succ,add_mul,one_mul]
    have step (p : ℕ) : (andThen (primeTest n S p r) (fun pass =>
        Comp.pay (overhead n S) (if pass then Comp.pure (.ok p) else primeLoop n S Y r T))).value.toOuterMeasure E ≤
        q + T*q := by
      apply Comp.failure_bind _ _ {o | o = .ok true ∧ ¬p.Prime} E q (T*q)
      · by_cases hp : p.Prime
        · simp [FasterSVP.RAM.prob,hp]
        · simpa [FasterSVP.RAM.prob,hp,Set.ofPred_eq_eq_singleton] using primeTest_error he n S p r hp
      · rintro (e|b) _ ok
        · simp [FasterSVP.RAM.prob,E,PMF.toOuterMeasure_pure_apply]
        · cases b with
          | false => simpa [FasterSVP.RAM.prob,E] using ih
          | true =>
            simp [FasterSVP.RAM.prob,E,(by simpa using ok),PMF.toOuterMeasure_pure_apply]
    calc
      _ ≤ 0 + (q+T*q) := by
        apply Comp.failure_bind _ _ ∅ E 0 (q+T*q) (by simp [FasterSVP.RAM.prob])
        rintro (e|a) _ _
        · simp [FasterSVP.RAM.prob,E,PMF.toOuterMeasure_pure_apply]
        · exact step (Y+a)
      _ = _ := by rw [zero_add,add_comm]

end Model
end LinftySVP.Layered.Main
