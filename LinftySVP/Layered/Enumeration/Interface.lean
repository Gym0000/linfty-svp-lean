import LinftySVP.Layered.Enumeration.Reports
import LinftySVP.Layered.Enumeration.Impl.WriteCertificate
import Mathlib.Order.PiLex

/-! Enumeration ABI. Windows passed to the search library
end before the persistent pages. The global window prices accesses to both. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm Structured LinftySVP.Layered.Main LinftySVP.Layered.Main.Model Moments
open Implementation (rationalInfNorm)
open scoped Classical

/-- Numeric witnesses are fixed before the input. The text must compute any
address or loop count it uses from RAM or from its own literals. -/
structure Polynomial where
  coefficient : ℕ
  degree : ℕ

def Polynomial.atInput (p : Polynomial) (a : Input) := (p.coefficient+1) * a.X^p.degree

structure Prices where
  coordinate : Polynomial
  slotPoly : Polynomial
  callback : Polynomial
  basic : Polynomial

def basicCredit (a : Input) := scaleCountBound a.n a.S * Wcap a.n a.S

namespace Prices
variable (p : Prices)
def slots (a : Input) := 2 + 3^a.n * p.slotPoly.atInput a
def keyWidth (a : Input) := a.n * (p.coordinate.atInput a + 2)
def basicFee (a : Input) := 3^a.n * p.basic.atInput a
def roundFee (a : Input) := p.basicFee a + p.callback.atInput a
def dispatchFee (a : Input) :=
  (a.n + 2) * p.roundFee a + 3 * p.callback.atInput a
def outputRoom (a : Input) := (p.slots a + 1) * ((a.n+2)*(2*p.coordinate.atInput a+64)*16)
def logBase (a : Input) := cap a.n a.S + p.outputRoom a
def indexA (a : Input) := p.logBase a + 4 + p.slots a * (3*a.n)
def indexB (a : Input) := p.indexA a + 64 + 2 * p.slots a
def vectors (a : Input) := p.indexB a + 64 + 2 * p.slots a + 12
def window (a : Input) : Window :=
  ⟨258, p.vectors a + 2 + p.slots a * (2*a.n), stdWidth a + p.keyWidth a + 8, by decide⟩
/-- Read-only descriptor computed at the root and passed in every journal packet. -/
def handle (a : Input) : List ℤ :=
  [a.n, a.S, p.coordinate.atInput a, p.logBase a, p.slots a, p.vectors a]
def logCells (a : Input) := Finset.Ico (p.logBase a) (p.indexA a)
def auxiliaryCells (a : Input) :=
  Finset.Ico (cap a.n a.S) (p.logBase a) ∪ Finset.Ico (p.indexA a) (p.window a).hi
/-- These inequalities are used only in proofs of capacity and word width. -/
structure Valid : Prop where
  width_cover : ∀ a, stdWidth a ≤ p.coordinate.atInput a
  slot_cover : ∀ a, 2 + (a.n + 1 + 2*(a.n+2)^2) * basicCredit a ≤ p.slots a

theorem Valid.output_cover {p : Prices} (h : p.Valid) (a : Input) :
    (p.slots a + 1) * ((a.n+2)*(stdWidth a+p.coordinate.atInput a+64)*16) ≤ p.outputRoom a := by
  have width := h.width_cover a
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ (by omega)))

/-- Two real calls, their parent instructions, and the dimension test on either branch. -/
theorem dispatchFee_covers_both_branches (a : Input) {wrapper : ℕ}
    (paid : 2 * (enterOps + leaveOps) + 8 + wrapper ≤ p.callback.atInput a) :
    2*p.callback.atInput a + (2*(enterOps+leaveOps)+6+wrapper) ≤ p.dispatchFee a ∧
    (a.n + 2)*p.roundFee a + p.callback.atInput a +
      (2*(enterOps+leaveOps)+8+wrapper) ≤ p.dispatchFee a := by
  unfold dispatchFee
  omega
end Prices

theorem six_word_handle_fits_pages (p : Prices) (a : Input)
    (d : GridData a.n) (z : Enumeration.Vec a.n) (xs ys : List (Enumeration.Vec a.n))
    (b : Candidate a.B) (hxs : xs.length ≤ Lcap a.n) (hys : ys.length ≤ Lcap a.n) :
    ([0] ++ seeded a ++ p.handle a).length + 1 ≤ page a.n a.S ∧
      (seeded a ++ p.handle a).length + 1 ≤ page a.n a.S ∧
      ((Main.Request.terminal d z xs ys b).payload ++ p.handle a).length + 1 ≤ page a.n a.S := by
  have hcap := packet_capacity a.n a.S
  have hseed := seeded_size a
  have hn1 := a.valid.1
  have htwo : (2 * a.n) * xs.length + (2 * a.n) * ys.length ≤ (4 * a.n + 16) * Lcap a.n := by
    have h := Nat.add_le_add (Nat.mul_le_mul_left (2 * a.n) hxs) (Nat.mul_le_mul_left (2 * a.n) hys)
    apply h.trans
    rw [Nat.add_mul]
    ring_nf
    omega
  have hwV : ∀ v : Enumeration.Vec a.n, (wordsV v).length = 2 * a.n := fun v => by
    simp [wordsV, wordsQ, List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm]
  have hwB : ∀ B : RationalBasis a.n, (wordsB B).length = 1 + 2 * a.n * a.n := fun B => by
    simp [wordsB, List.length_flatten, List.map_ofFn, Function.comp_def, hwV, Nat.mul_comm, Nat.add_comm]
  simp only [packetPadding] at hcap
  have hn2 : 1 ≤ a.n * a.n := Nat.mul_pos hn1 hn1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prices.handle, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [Prices.handle, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [Nat.mul_assoc] at htwo
    simp only [Main.Request.payload, gammaWords, gridWords, wordsQ, Prices.handle,
      List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
      listWords_length, hwB, hwV, Nat.mul_assoc]
    omega

def reserve (D : Finset ℕ) : HProp := fun h => ∃ u : ℕ → ℤ, h = Heap.slice D u
def virgin (p : Prices) (a : Input) := reserve (p.logCells a)
def auxiliary (p : Prices) (a : Input) := reserve (p.auxiliaryCells a)

theorem initialFrame (p : Prices) (a : Input) :
    holds (((raw a ∗ virgin p a) ∗ auxiliary p a) ∗ emp) (loadBits (encodeBasis a.B)) := by
  rw [sep_emp]
  let D := Finset.range (cap a.n a.S)
  let J := p.logCells a
  let A := p.auxiliaryCells a
  have lo : cap a.n a.S ≤ p.logBase a := Nat.le_add_right .. 
  have mid : p.logBase a ≤ p.indexA a := by unfold Prices.indexA; omega
  have dj : Disjoint D J := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := Finset.mem_range.mp hi
    have h' := (Finset.mem_Ico.mp hj).1
    omega
  have da : Disjoint (D ∪ J) A := by
    apply Finset.disjoint_left.mpr
    intro i hi ha
    simp only [D,J,A,Prices.auxiliaryCells,Prices.logCells,Finset.mem_union,
      Finset.mem_range,Finset.mem_Ico] at hi ha
    grind
  exact ⟨(D ∪ J) ∪ A, slice_sep da (slice_sep dj rfl ⟨_,rfl⟩) ⟨_,rfl⟩⟩

/-- The chronological log includes stale epochs and duplicate records. -/
structure Journal (n : ℕ) where
  rows : List (Vec n)
  first : ℕ
  rho : ℚ

def Journal.active {n} (j : Journal n) := (j.rows.drop j.first).toFinset
def Journal.seed (a : Input) : Journal a.n :=
  ⟨[(initial a.B a.valid).val], 0, rationalInfNorm (initial a.B a.valid).val⟩

def Journal.push {n} (B : RationalBasis n) (j : Journal n) (v : Vec n) : Journal n :=
  match checked B v with
  | none => j
  | some c =>
    if rationalInfNorm c.val < j.rho then ⟨j.rows ++ [c.val], j.rows.length, rationalInfNorm c.val⟩
    else if rationalInfNorm c.val = j.rho then {j with rows := j.rows ++ [c.val]}
    else j

def Journal.Agrees {n B} (j : Journal n) (m : MinSet B) :=
  j.first ≤ j.rows.length ∧ j.rho = m.rho ∧ j.active = m.S

theorem Journal.seed_agrees (a : Input) : (Journal.seed a).Agrees (MinSet.seed (initial a.B a.valid)) := by
  simp [Journal.Agrees,Journal.seed,Journal.active,MinSet.seed]

theorem Journal.push_agrees {n} {B : RationalBasis n} (j : Journal n) (m : MinSet B)
    (h : j.Agrees m) (v : Vec n) :
    (j.push B v).Agrees ((checked B v).elim m m.add) := by
  obtain ⟨room,radius,live⟩ := h
  cases hc : checked B v with
  | none => exact (by simpa [Journal.push,hc,Journal.Agrees] using And.intro room (And.intro radius live))
  | some c =>
    by_cases better : rationalInfNorm c.val < m.rho
    · simp [Journal.push,hc,radius,better,MinSet.add,Journal.Agrees,Journal.active,MinSet.seed]
    by_cases tie : rationalInfNorm c.val = m.rho
    · simp [Journal.push,hc,radius,tie,MinSet.add,Journal.Agrees,Journal.active,
        List.drop_append_of_le_length room,show (j.rows.drop j.first).toFinset = m.S from live]
      omega
    · simpa [Journal.push,hc,radius,better,tie,MinSet.add,Journal.Agrees] using
        And.intro room (And.intro radius live)

theorem Journal.fold_agrees {n} {B : RationalBasis n} (os : List (ReportOccurrence n))
    (j : Journal n) (m : MinSet B) (h : j.Agrees m) :
    (os.foldl (fun acc o => acc.push B o.diff) j).Agrees (collectReports m os) := by
  induction os generalizing j m with
  | nil => exact h
  | cons o os ih =>
    have step := j.push_agrees m h o.diff
    cases ck : checked B o.diff with
    | none => simpa [collectReports,verified,ck] using ih (j.push B o.diff) m (by simpa [ck] using step)
    | some c => simpa [collectReports,verified,ck] using ih (j.push B o.diff) (m.add c) (by simpa [ck] using step)

def recordWords (a : Input) (v : Vec a.n) : List ℤ := wordsV v ++ List.ofFn (coord a.B v)

theorem column_coordinates (a : Input) (col : Fin a.n) :
    coord a.B (column a.B a.valid col).val = Pi.single col 1 := by
  have eqn : (column a.B a.valid col).val = latticeMap a.B (Pi.single col 1) := by
    ext i
    simp [column, latticeMap_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  funext i
  simp only [eqn, coord, Implementation.rationalCoordinates_latticeMap a.B a.valid.2]
  exact Rat.num_intCast _

/-- Scanning the input columns for the seed determines a unique index, including
when several columns attain the same norm. Its stored coordinates are the unit column. -/
theorem initial_unique_column (a : Input) :
    ∃! col : Fin a.n, (initial a.B a.valid).val = (column a.B a.valid col).val := by
  obtain ⟨col, hcol⟩ := initial_column a.B a.valid
  refine ⟨col, congrArg Subtype.val hcol, ?_⟩
  intro j hj
  have coords := congrArg (coord a.B) (hj.symm.trans (congrArg Subtype.val hcol))
  rw [column_coordinates, column_coordinates] at coords
  by_contra ne
  have atJ := congrFun coords j
  simp [ne] at atJ

theorem seed_recordWords (a : Input) (col : Fin a.n)
    (hit : (initial a.B a.valid).val = (column a.B a.valid col).val) :
    recordWords a (initial a.B a.valid).val =
      wordsV (initial a.B a.valid).val ++ List.ofFn (Pi.single col (1 : ℤ)) := by
  simp only [recordWords, hit, column_coordinates]

private theorem scan_count {n} (fee : ℕ) (os : List (ReportOccurrence n)) (left : ℕ) :
    (scanTrace fee os left).processed.length * fee ≤ left := by
  induction os generalizing left with
  | nil => simp [scanTrace]
  | cons o os ih =>
    by_cases h : fee ≤ left
    · simp only [scanTrace,guardWork_def,ite_eq_left h,List.length_cons,Nat.succ_mul]
      have sub := ih (left-fee)
      omega
    · simp [scanTrace,guardWork_def,h]

private theorem group_count {n} (L R : OccurrenceList (Vec n)) (ell : ℚ) (fee : ℕ)
    (st : TerminalTrace n × ℕ) (g : Search.Terminal.Group (Search.Terminal.TaggedID L R)) :
    let next := groupTrace L R ell fee st g
    next.1.processed.length*fee + next.2 ≤ st.1.processed.length*fee + st.2 := by
  rcases st with ⟨t,left⟩
  let setup := groupSetup n fee (Search.Terminal.leftIds g).length (Search.Terminal.rightIds g).length
  let os := groupOccurrences L R ell g
  by_cases stopped : t.stop.isSome
  · simp [groupTrace,stopped]
  by_cases h : setup ≤ left
  · have used := scan_count fee os (left-setup)
    have scheduled := Nat.mul_le_mul_right fee (scanTrace_prefix fee os (left-setup)).1.length_le
    change (groupTrace L R ell fee (t,left) g).1.processed.length*fee +
      (groupTrace L R ell fee (t,left) g).2 ≤ _
    have paid : guardWork left setup = .ok (left-setup) := by simp [guardWork_def,h]
    dsimp only [setup] at paid
    simp only [groupTrace,ite_eq_right stopped,paid,List.length_append,Nat.add_mul]
    dsimp only [setup,os] at used scheduled
    omega
  · have abort : guardWork left setup = .error .work := by simp [guardWork_def,h]
    dsimp only [setup] at abort
    simp [groupTrace,stopped,abort]

/-- Each processed occurrence, including a rejected or duplicate difference,
consumes the original search credit even on a stopped traversal. -/
theorem terminalTrace_count {n} (B : RationalBasis n) (fee work : ℕ) (g : GridData n)
    (z : Vec n) (xs ys : List (Vec n)) :
    (terminalTrace B fee work g z xs ys).processed.length*fee ≤ work := by
  let L := OccurrenceList.ofList xs
  let R := OccurrenceList.ofList ys
  let start := (1+xs.length+ys.length)*fee
  let cost (st : TerminalTrace n × ℕ) := st.1.processed.length*fee + st.2
  have fold (gs : List (Search.Terminal.Group (Search.Terminal.TaggedID L R))) (st) :
      cost (gs.foldl (groupTrace L R g.ell fee) st) ≤ cost st := by
    induction gs generalizing st with
    | nil => exact le_rfl
    | cons hd tl ih => exact (ih _).trans (group_count L R g.ell fee st hd)
  by_cases h : start ≤ work
  · let gs := Search.Terminal.labelGroups L R (label B g.gamma z)
    let st : TerminalTrace n × ℕ := (⟨[],none,start⟩, work-start)
    have bound := fold gs st
    have hw : cost st ≤ work := by simp [cost,st]
    have paid : guardWork work start = .ok (work-start) := by simp [guardWork_def,h]
    dsimp only [start] at paid
    simp only [terminalTrace,paid]
    exact (Nat.le_add_right _ (gs.foldl (groupTrace L R g.ell fee) st).2).trans (bound.trans hw)
  · have abort : guardWork work start = .error .work := by simp [guardWork_def,h]
    dsimp only [start] at abort
    simp [terminalTrace,abort]

theorem terminalReportCount (a : Input) (g : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) :
    (terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) g z xs ys).processed.length ≤ Wcap a.n a.S :=
  (Nat.le_mul_of_pos_right _ (show 0 < overhead a.n a.S by change 0 < 10^60*(a.n+a.S+1)^128; positivity)).trans
    (terminalTrace_count ..)

theorem roundCapacity {p : Prices} (valid : p.Valid) (a : Input) : 1 + (a.n + 1) * basicCredit a ≤ p.slots a := by
  have h : a.n + 1 ≤ a.n + 1 + 2*(a.n+2)^2 := Nat.le_add_right ..
  exact (Nat.add_le_add (by decide : 1 ≤ 2) (Nat.mul_le_mul_right _ h)).trans (valid.slot_cover a)

def Prices.recordKey (p : Prices) (a : Input) (z : Fin a.n → ℤ) : ℕ :=
  let H := p.coordinate.atInput a
  (List.ofFn z).foldl (fun k t => k * 2^(H+2) + (t + 2^H).toNat) 0

private theorem digit_bounds_of_bits {t : ℤ} {H : ℕ} (ht : bits t ≤ H) :
    0 < t + (2 : ℤ) ^ H ∧ ((t + (2 : ℤ) ^ H).toNat : ℤ) = t + (2 : ℤ) ^ H ∧
      (t + (2 : ℤ) ^ H).toNat < 2 ^ (H + 2) := by
  have habsZ : |(t : ℤ)| < (2 : ℤ) ^ H := by
    have h1 : (t.natAbs : ℤ) < (2 : ℤ) ^ H := by exact_mod_cast (Nat.size_le.mp ht)
    simpa only [Int.natCast_natAbs] using h1
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp habsZ
  have hpos : 0 < t + (2 : ℤ) ^ H := by omega
  have hcast : ((t + (2 : ℤ) ^ H).toNat : ℤ) = t + (2 : ℤ) ^ H := Int.toNat_of_nonneg hpos.le
  have hltZ : t + (2 : ℤ) ^ H < (2 : ℤ) ^ (H + 2) := by
    rw [pow_add]
    norm_num
    omega
  have hlt : (t + (2 : ℤ) ^ H).toNat < 2 ^ (H + 2) := by
    exact_mod_cast (hcast.trans_lt hltZ)
  exact ⟨hpos, hcast, hlt⟩

private theorem fold_radix_upper (B : ℕ) (xs : List ℤ) (H : ℕ)
    (hB : B = 2 ^ (H + 2)) (hxs : ∀ t ∈ xs, bits t ≤ H) :
    ∀ {acc A : ℕ}, acc < A →
      xs.foldl (fun k t => k * B + (t + 2 ^ H).toNat) acc < A * B ^ xs.length := by
  induction xs with
  | nil =>
    intro acc A hacc
    simpa using hacc
  | cons x xs ih =>
    intro acc A hacc
    have hx := (digit_bounds_of_bits (hxs x (by simp))).2.2
    rw [← hB] at hx
    have hstep : acc * B + (x + 2 ^ H).toNat < (acc + 1) * B := by
      rw [Nat.add_mul, one_mul]
      omega
    have hrec := ih (fun t ht => hxs t (by simp [ht]))
      (hstep.trans_le (Nat.mul_le_mul_right B hacc))
    simpa [List.length_cons, pow_succ', Nat.mul_assoc] using hrec

private theorem fold_radix_lower (B : ℕ) (xs : List ℤ) (H : ℕ) :
    ∀ acc : ℕ, acc * B ^ xs.length ≤ xs.foldl (fun k t => k * B + (t + 2 ^ H).toNat) acc := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    have h1 : (acc * B) * B ^ xs.length ≤
        (acc * B + (x + 2 ^ H).toNat) * B ^ xs.length :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have h2 := ih (acc * B + (x + 2 ^ H).toNat)
    simpa [List.length_cons, pow_succ', Nat.mul_assoc] using h1.trans h2

private theorem fold_radix_lt_iff (H : ℕ) :
    ∀ (xs ys : List ℤ), xs.length = ys.length →
      (∀ t ∈ xs, bits t ≤ H) → (∀ t ∈ ys, bits t ≤ H) →
      ∀ acc : ℕ,
        xs.foldl (fun k t => k * 2 ^ (H + 2) + (t + 2 ^ H).toNat) acc <
          ys.foldl (fun k t => k * 2 ^ (H + 2) + (t + 2 ^ H).toNat) acc ↔
        List.Lex (· < ·) xs ys
  | [], [], _, _, _, acc => by simp
  | x :: xs, y :: ys, hlen, hxs, hys, acc => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    have hx := digit_bounds_of_bits (hxs x (by simp))
    have hy := digit_bounds_of_bits (hys y (by simp))
    let dx := (x + 2 ^ H).toNat
    let dy := (y + 2 ^ H).toNat
    have hdx_lt_dy : dx < dy ↔ x < y := by
      have : (dx : ℤ) < (dy : ℤ) ↔ x < y := by
        dsimp [dx, dy]
        omega
      exact (Int.ofNat_lt.symm).trans this
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hdlt : dx < dy := hdx_lt_dy.mpr hlt
      have hup := fold_radix_upper (2 ^ (H + 2)) xs H rfl
        (fun t ht => hxs t (by simp [ht])) (Nat.lt_succ_self (acc * 2 ^ (H + 2) + dx))
      have hlow := fold_radix_lower (2 ^ (H + 2)) ys H (acc * 2 ^ (H + 2) + dy)
      rw [hlen'] at hup
      have hfold_lt : (x :: xs).foldl (fun k t => k * 2 ^ (H + 2) + (t + 2 ^ H).toNat) acc <
          (y :: ys).foldl (fun k t => k * 2 ^ (H + 2) + (t + 2 ^ H).toNat) acc :=
        hup.trans_le ((Nat.mul_le_mul_right _ (by omega)).trans hlow)
      exact ⟨fun _ => List.Lex.rel hlt, fun _ => hfold_lt⟩
    · simp only [List.foldl_cons]
      rw [fold_radix_lt_iff H xs ys hlen'
        (fun t ht => hxs t (by simp [ht])) (fun t ht => hys t (by simp [ht]))]
      refine ⟨List.Lex.cons, ?_⟩
      intro hlex
      cases hlex with
      | rel hne => exact (lt_irrefl x hne).elim
      | cons hrest => exact hrest
    · have hdgt : dy < dx := by
        have h1 : (y + (2 : ℤ) ^ H) < (x + (2 : ℤ) ^ H) := by omega
        exact_mod_cast (hy.2.1.trans_lt (h1.trans_eq hx.2.1.symm))
      have hup := fold_radix_upper (2 ^ (H + 2)) ys H rfl
        (fun t ht => hys t (by simp [ht])) (Nat.lt_succ_self (acc * 2 ^ (H + 2) + dy))
      have hlow := fold_radix_lower (2 ^ (H + 2)) xs H (acc * 2 ^ (H + 2) + dx)
      rw [← hlen'] at hup
      have hfold_gt : (y :: ys).foldl (fun k t => k * 2 ^ (H + 2) + (t + 2 ^ H).toNat) acc <
          (x :: xs).foldl (fun k t => k * 2 ^ (H + 2) + (t + 2 ^ H).toNat) acc :=
        hup.trans_le ((Nat.mul_le_mul_right _ (by omega)).trans hlow)
      constructor
      · intro hcontr; exact (lt_asymm hcontr hfold_gt).elim
      · intro hlex
        cases hlex with
        | rel hlt => exact (lt_asymm hlt hgt).elim
        | cons _ => exact (lt_irrefl x hgt).elim
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen

private theorem list_lex_ofFn_iff {m : ℕ} (f g : Fin m → ℤ) :
    List.Lex (· < ·) (List.ofFn f) (List.ofFn g) ↔ toLex f < toLex g := by
  induction m with
  | zero =>
    constructor
    · intro h; nomatch h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    constructor
    · intro hlex
      generalize hx : f 0 = x at hlex
      generalize hy : g 0 = y at hlex
      cases hlex with
      | rel h0 =>
        rw [← hx, ← hy] at h0
        exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, h0⟩
      | cons hrest =>
        obtain ⟨i, hpre, hlt⟩ := (ih (fun k => f k.succ) (fun k => g k.succ)).mp hrest
        refine ⟨i.succ, ?_, hlt⟩
        intro j hj
        cases j using Fin.cases with
        | zero => exact hx.trans hy.symm
        | succ k => exact hpre k (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hpre, hlt⟩
      cases i using Fin.cases with
      | zero => exact List.Lex.rel hlt
      | succ k =>
        have h0 : f 0 = g 0 := hpre 0 (Fin.succ_pos k)
        rw [h0]
        apply List.Lex.cons
        exact (ih (fun t => f t.succ) (fun t => g t.succ)).mpr
          ⟨k, fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩

/-- Comparison of packed keys agrees with lexicographic comparison of signed coordinates. -/
theorem recordKey_lt_and_strictMono_lex (p : Prices) (a : Input) (z₁ z₂ : Fin a.n → ℤ)
    (hz₁ : ∀ i, bits (z₁ i) ≤ p.coordinate.atInput a)
    (hz₂ : ∀ i, bits (z₂ i) ≤ p.coordinate.atInput a) :
    p.recordKey a z₁ < 2 ^ (p.keyWidth a) ∧
      (p.recordKey a z₁ < p.recordKey a z₂ ↔ toLex z₁ < toLex z₂) ∧
      (p.recordKey a z₁ = p.recordKey a z₂ ↔ z₁ = z₂) := by
  have hmem₁ : ∀ t ∈ List.ofFn z₁, bits t ≤ p.coordinate.atInput a := by
    intro t ht; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact hz₁ i
  have hmem₂ : ∀ t ∈ List.ofFn z₂, bits t ≤ p.coordinate.atInput a := by
    intro t ht; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact hz₂ i
  have hlt_pow : p.recordKey a z₁ < 2 ^ (p.keyWidth a) := by
    have hup := fold_radix_upper (2 ^ (p.coordinate.atInput a + 2)) (List.ofFn z₁)
      (p.coordinate.atInput a) rfl hmem₁ (show 0 < 1 by decide)
    simpa [Prices.recordKey, Prices.keyWidth, List.length_ofFn, ← pow_mul, Nat.mul_comm] using hup
  have hlt_iff : p.recordKey a z₁ < p.recordKey a z₂ ↔ toLex z₁ < toLex z₂ := by
    unfold Prices.recordKey
    rw [fold_radix_lt_iff _ (List.ofFn z₁) (List.ofFn z₂) (by simp) hmem₁ hmem₂ 0,
      list_lex_ofFn_iff]
  have heq_iff : p.recordKey a z₁ = p.recordKey a z₂ ↔ z₁ = z₂ := by
    constructor
    · intro heq
      rcases lt_trichotomy (toLex z₁) (toLex z₂) with hlt | hlex_eq | hgt
      · exact (ne_of_lt (hlt_iff.mpr hlt) heq).elim
      · exact ofLex.injective (congrArg ofLex hlex_eq)
      · have hrev := (fold_radix_lt_iff _ (List.ofFn z₂) (List.ofFn z₁) (by simp) hmem₂ hmem₁ 0).mpr
          ((list_lex_ofFn_iff z₂ z₁).mpr hgt)
        exact (ne_of_gt hrev heq).elim
    · rintro rfl; rfl
  exact ⟨hlt_pow, hlt_iff, heq_iff⟩

theorem recordKey_lt_two_pow (p : Prices) (a : Input) (z : Fin a.n → ℤ)
    (hz : ∀ i, bits (z i) ≤ p.coordinate.atInput a) : p.recordKey a z < 2 ^ p.keyWidth a :=
  (recordKey_lt_and_strictMono_lex p a z z hz hz).1

theorem recordKey_lt_iff_lex (p : Prices) (a : Input) (u v : Fin a.n → ℤ)
    (hu : ∀ i, bits (u i) ≤ p.coordinate.atInput a) (hv : ∀ i, bits (v i) ≤ p.coordinate.atInput a) :
    p.recordKey a u < p.recordKey a v ↔ toLex u < toLex v :=
  (recordKey_lt_and_strictMono_lex p a u v hu hv).2.1

theorem recordKey_eq_iff (p : Prices) (a : Input) (u v : Fin a.n → ℤ)
    (hu : ∀ i, bits (u i) ≤ p.coordinate.atInput a) (hv : ∀ i, bits (v i) ≤ p.coordinate.atInput a) :
    p.recordKey a u = p.recordKey a v ↔ u = v :=
  (recordKey_lt_and_strictMono_lex p a u v hu hv).2.2

/-- Four header words and 3n words per occurrence. The unseen suffix is owned
and may be uninitialized. Rows above the current epoch still occupy capacity. -/
def journalRep (p : Prices) (a : Input) (j : Journal a.n) : HProp := fun h =>
  j.rows.length ≤ p.slots a ∧ j.first < j.rows.length ∧
  (∀ v ∈ j.rows, v ∈ lattice a.B ∧ v ≠ 0 ∧ WordBound a (wordsV v) ∧
    ∀ i, bits (coord a.B v i) ≤ p.coordinate.atInput a) ∧
  (∀ v ∈ j.active, rationalInfNorm v = j.rho) ∧
  (IsArray (p.logBase a)
    ([(j.first : ℤ), (j.rows.length : ℤ)] ++ wordsQ j.rho ++ j.rows.flatMap (recordWords a)) ∗
    Junk (p.logBase a+4+3*a.n*j.rows.length) ((p.slots a-j.rows.length)*(3*a.n))) h

def collection (p : Prices) (a : Input) (upper : ℕ) (s : Finset (Vec a.n)) : HProp :=
  fun h => ∃ j, j.rows.length ≤ upper ∧ j.active = s ∧ journalRep p a j h

def liveCollection (p : Prices) (a : Input) (upper : ℕ) (m : MinSet a.B) : HProp :=
  fun h => ∃ j, j.rows.length ≤ upper ∧ j.active = m.S ∧ j.rho = m.rho ∧ journalRep p a j h

theorem journalRep_rho_eq_of_active {p a j h} (stored : journalRep p a j h)
    (m : MinSet a.B) (active : j.active = m.S) : j.rho = m.rho := by
  obtain ⟨v, hv⟩ := m.nonempty
  exact (stored.2.2.2.1 v (active.symm ▸ hv)).symm.trans (m.atRadius v hv)

theorem collection_eq_liveCollection (p : Prices) (a : Input) (upper : ℕ) (m : MinSet a.B) :
    collection p a upper m.S = liveCollection p a upper m := by
  funext h
  exact propext ⟨fun ⟨j, bound, active, hj⟩ =>
    ⟨j, bound, active, journalRep_rho_eq_of_active hj m active, hj⟩,
    fun ⟨j, bound, active, _, hj⟩ => ⟨j, bound, active, hj⟩⟩

def readVector (n start : ℕ) (m : Memory) : Vec n := fun i =>
  (m (start+2*i.val) : ℚ) / (m (start+2*i.val+1) : ℚ)

def readCollection (p : Prices) (a : Input) (m : Memory) : Finset (Vec a.n) :=
  let first := (m (p.logBase a)).toNat
  let used := (m (p.logBase a+1)).toNat
  ((List.range (used-first)).map fun i =>
    readVector a.n (p.logBase a+4+(first+i)*(3*a.n)) m).toFinset

def resultRep (p : Prices) (a : Input) (w : Window) (upper : ℕ) (s : Finset (Vec a.n)) :=
  packet w (p.handle a) ∗ collection p a upper s

/-- Stable radix order with the first signed coordinate most significant.
Reconstructing a vector from its original-basis key is a mathematical decoder. -/
def ordered (a : Input) (s : Finset (Vec a.n)) : List (Vec a.n) :=
  let keys := s.image (fun v => toLex (coord a.B v))
  (keys.sort (· ≤ ·)).map fun k => latticeMap a.B (ofLex k)

def readVectors (p : Prices) (a : Input) (m : Memory) : List (Vec a.n) :=
  List.ofFn fun i : Fin (m (p.vectors a+1)).toNat =>
    readVector a.n (p.vectors a+2+i.val*(2*a.n)) m

def readsAs {α : Type} (read : Memory → α) (x : α) (h : Heap) : Prop :=
  ∀ m : Memory, (∀ i z, h i = some z → m i = z) → read m = x

theorem readsAs_holds {α : Type} {read : Memory → α} {x : α} {h : HProp}
    (stable : ∀ u, h u → readsAs read x u) {m : Memory} (hm : holds h m) : read m = x := by
  obtain ⟨D,hD⟩ := hm
  apply stable _ hD m
  intro i z hz
  by_cases hi : i ∈ D <;> simp_all [Heap.slice]

def writerReady (p : Prices) (a : Input) (vs : List (Vec a.n)) : HProp := fun h =>
  Write.Fits (p.window a) (p.vectors a) a.n vs ∧
  (encodeVectorList vs).length ≤ p.outputRoom a ∧ readsAs (readVectors p a) vs h ∧
  (Write.port (p.vectors a) vs).pre () h

def publishedList (p : Prices) (a : Input) : Option (List (Vec a.n)) → HProp
  | some vs => (Write.port (p.vectors a) vs).post (some vs)
  | none => fun _ => False

/-- Ghost seen-set is used only to couple the persistent loop to fresh report
rounds. Only the live minimum is decoded at the result port. -/
def collectRounds (r : Reduction) (a : Input) : ℕ → Comp (MinSet a.B × Finset (Vec a.n))
  | 0 => Comp.pure (.seed (initial a.B a.valid), ∅)
  | k+1 => (collectRounds r a k).bind fun prev =>
      mapC (fun s => (s.minima, prev.2 ∪ s.reports)) (basicReportsFrom r a.B a.valid prev.1)

def smallSet (a : Input) : Finset (Vec a.n) := {(initial a.B a.valid).val, -(initial a.B a.valid).val}

def solveSet (r : Reduction) (a : Input) : Comp (Finset (Vec a.n)) :=
  if a.n < 2 then Comp.pure (smallSet a)
  else mapC (fun s => s.1.S) (collectRounds r a (a.n + 1))

/-- A uniform count for a physical phase. Its certificate bounds actual time
at every supported return, including interrupted search paths. -/
def budgeted {α : Type} (fee : ℕ) (law : PMF α) : Comp α :=
  ⟨law.map fun x => (x,fee)⟩

@[simp] theorem budgeted_value {α : Type} (k : ℕ) (law : PMF α) : (budgeted k law).value = law := by
  simp only [budgeted,Comp.value,PMF.map_comp]
  exact PMF.map_id law

theorem budgeted_ops {α : Type} (fee : ℕ) (law : PMF α) : (budgeted fee law).OpsLe fee := by
  rintro z hz
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact le_rfl

inductive Id
  | checkCoordinates | candidateSet | terminalCollect | basicCollect | amplifyCollect
  | exactSmallAll | dispatchAll | radixDedup | writeAll
  deriving DecidableEq

inductive Request (a : Input) : Id → Type
  | coordinates (v : Vec a.n) : Request a .checkCoordinates
  | seed : Request a .candidateSet
  | update (j : Journal a.n) (b : Candidate a.B) (v : Vec a.n) : Request a .candidateSet
  | keep (j : Journal a.n) : Request a .candidateSet
  | terminal (g : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (b : Candidate a.B)
      (j : Journal a.n) : Request a .terminalCollect
  | basic (m : MinSet a.B) (upper : ℕ) : Request a .basicCollect
  | amplify : Request a .amplifyCollect
  | small : Request a .exactSmallAll
  | dispatch : Request a .dispatchAll
  | dedup : Request a .radixDedup
  | write : Request a .writeAll

def coordinateReply (a : Input) (v : Vec a.n) : List ℤ :=
  if v ∈ lattice a.B ∧ v ≠ 0 then 0 :: List.ofFn (coord a.B v) else [-1]

def checkedKeys (p : Prices) (a : Input) (v : Vec a.n) : Prop :=
  v ∈ lattice a.B → v ≠ 0 →
    ∀ i, bits (coord a.B v i) ≤ p.coordinate.atInput a

def packetResult (w : Window) (entry : HProp) (side : HProp) (c : Comp (List ℤ)) : Protocol :=
  ⟨Unit,List ℤ, fun _ => entry, fun xs => packet w xs ∗ side, readPacket w, fun _ => c⟩

def setPort (p : Prices) (a : Input) (w : Window) (entry : HProp) (upper : ℕ)
    (c : Comp (Finset (Vec a.n))) : Protocol :=
  ⟨Unit,Finset (Vec a.n), fun _ => entry, resultRep p a w upper, readCollection p a, fun _ => c⟩

def port (p : Prices) (r : Reduction) (a : Input) (w : Window) :
    {i : Id} → Request a i → Protocol
  | _, .coordinates x =>
    let input := localPre w a 2 (wordsB a.B ++ wordsV x)
    ⟨Unit,List ℤ, fun _ => input, fun xs h => checkedKeys p a x ∧ packet w xs h, readPacket w,
      fun _ => costed (p.callback.atInput a) (coordinateReply a x)⟩
  | _, .seed =>
    packetResult w (localPre w a 3 ([0] ++ seeded a ++ p.handle a) ∗ virgin p a)
      (journalRep p a (.seed a)) (costed (p.callback.atInput a) (p.handle a))
  | _, .update j b x =>
    packetResult w (localPre w a 5 ([1] ++ wordsB a.B ++ wordsV b.val ++ wordsV x ++ p.handle a) ∗
      journalRep p a j) (journalRep p a (j.push a.B x))
      (costed (2*p.callback.atInput a) (wordsV (Main.Model.update b x).val ++ p.handle a))
  | _, .keep j =>
    packetResult w (localPre w a 2 ([2] ++ p.handle a) ∗ journalRep p a j) (journalRep p a j)
      (costed (p.callback.atInput a) (p.handle a))
  | _, .terminal g z xs ys b j =>
    let old : Main.Request a .terminal := .terminal g z xs ys b
    let t := terminalTrace a.B (overhead a.n a.S) (Wcap a.n a.S) g z xs ys
    let final := t.processed.foldl (fun acc o => acc.push a.B o.diff) j
    let reply := answerWords (fun _ : Unit => []) (match t.stop with | none => .ok () | some e => .error e)
    packetResult w (localPre w a 10 (old.payload ++ p.handle a) ∗ journalRep p a j) (journalRep p a final)
      (costed (t.ops + (1+t.processed.length)* (3*p.callback.atInput a) + packetGlue a.n a.S)
        (reply ++ wordsV (shadowBest b t.processed).val ++ p.handle a))
  | _, .basic m upper =>
    setPort p a w (localPre w a (treeDepth a.n+20) (seeded a ++ p.handle a) ∗ collection p a upper m.S)
      (upper+basicCredit a) (budgeted (p.basicFee a)
        ((basicReportsFrom r a.B a.valid m).value.map fun s => s.minima.S))
  | _, .amplify =>
    setPort p a w (localPre w a (treeDepth a.n+26) (seeded a ++ p.handle a) ∗ journalRep p a (.seed a))
      (p.slots a) (budgeted ((a.n + 2)*p.roundFee a)
        ((collectRounds r a (a.n + 1)).value.map fun s => s.1.S))
  | _, .small =>
    setPort p a w (localPre w a 3 (wordsB a.B ++ p.handle a) ∗ journalRep p a (.seed a))
      2 (costed (p.callback.atInput a) (smallSet a))
  | _, .dispatch =>
    setPort p a w (ready a w ∗ virgin p a) (p.slots a)
      (budgeted (p.dispatchFee a) (solveSet r a).value)
  | _, .dedup =>
    ⟨Finset (Vec a.n),List (Vec a.n), fun s => resultRep p a w (p.slots a) s ∗ auxiliary p a,
      writerReady p a, readVectors p a, fun s => costed ((p.slots a+1)*p.callback.atInput a) (ordered a s)⟩
  | _, .write =>
    ⟨List (Vec a.n),Option (List (Vec a.n)), writerReady p a, publishedList p a, decodeAllOutput a.n,
      fun vs => costed (25*min (encodeVectorList vs).length (p.outputRoom a)+88) (some vs)⟩

/-- Capacity credits include repeated reports and every old epoch. Local packet
sizing is part of the represented input, as in the frozen ABI. -/
def available (p : Prices) (r : Reduction) (a : Input) (w : Window) {i : Id} (q : Request a i) : Prop :=
  w.hi ≤ (rootWindow a).hi ∧ w.width ≤ (rootWindow a).width ∧
    match q with
    | .coordinates x => WordBound a (wordsV x)
    | .seed | .keep _ | .amplify => True
    | .update j b x => j.rows.length < p.slots a ∧ incumbent a b ∧ WordBound a (wordsV x)
    | .terminal g z xs ys b j =>
      TerminalAt r a g z xs ys ∧ incumbent a b ∧ j.rows.length + Wcap a.n a.S ≤ p.slots a
    | .basic _ upper => upper + basicCredit a ≤ p.slots a
    | .small => a.n < 2
    | .dispatch | .dedup | .write => w = rootWindow a

/-- Interior calls have a parked parent and a child packet. Publication is a
tail call whose public buffer also owns the former low registers. -/
inductive Site
  | coordinates | seed | reportUpdate | terminal | round | roundUpdate | smallSolver | largeSolver | write
  deriving DecidableEq

def Site.child : Site → Id
  | .coordinates => .checkCoordinates
  | .seed | .reportUpdate | .roundUpdate => .candidateSet
  | .terminal => .terminalCollect | .round => .basicCollect
  | .smallSolver => .exactSmallAll | .largeSolver => .amplifyCollect | .write => .writeAll

def Site.mode {a : Input} : (s : Site) → Request a s.child → Prop
  | .seed, .seed | .reportUpdate, .update .. | .roundUpdate, .keep _ => True
  | .seed, _ | .reportUpdate, _ | .roundUpdate, _ => False
  | _, _ => True

end LinftySVP.Layered.Enumeration
