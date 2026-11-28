import LinftySVP.Layered.Impl.Gamma.Draw
import LinftySVP.Implementation.NonzeroVectorRuntime
import LinftySVP.Layered.Impl.Gamma.Arithmetic
import LinftySVP.Layered.Impl.Gamma.Digits
import LinftySVP.Layered.Impl.Gamma.Packet
import LinftySVP.Layered.Impl.Gamma.Pivot
import LinftySVP.Layered.Impl.Gamma.Row
import LinftySVP.Layered.Impl.Gamma.Range
import LinftySVP.Layered.Impl.Gamma.Column
import LinftySVP.Layered.Impl.Gamma.Bounds
import LinftySVP.Layered.Impl.Gamma.Publish

/-! Interfaces between bounded sampling, integer pivot arithmetic, and the
Gamma packet of the main model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma

open Algorithm Structured Model
open scoped Classical

/-- The bounded draw already returns the positive rank on success. -/
def finish {n : ℕ} (B : RationalBasis n) (p : ℕ) (z : ℤ) : Answer (Model.Gamma n) :=
  if 0 < z ∧ z.toNat - 1 < p^n - 1 then
    let u := digits n p z.toNat
    .ok ⟨p, u, gammaBasis B p u⟩
  else .error .random

theorem model_value {n : ℕ} (B : RationalBasis n) (p : ℕ) :
    (Model.gamma B p).value =
      (Pilot.CoordinateDraw.model (p^n - 1, attempts n (inputSize B))).value.map
        (finish B p) := by
  unfold Model.gamma andThen uniform
  rw [Comp.value_bind, value_mapC, PMF.bind_map, PMF.map]
  congr 1
  funext z
  by_cases h : 0 < z ∧ z.toNat - 1 < p^n - 1
  · have hz : z.toNat - 1 + 1 = z.toNat := by omega
    simp [h, finish, hz, costed_value]
    rfl
  · simp [h, finish]

theorem supported_words (bound : GammaWordsBound) (a : Input) {ell : ℚ} {p : ℕ}
    (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p)
    {g : Model.Gamma a.n} (hg : Except.ok g ∈ (Model.gamma a.B p).value.support) :
    WordBound a (gammaWords g) :=
  bound a ell he g ⟨p, hp, hg⟩

theorem digits_ne_zero {n p : ℕ} [NeZero p] (x : Fin (p^n - 1)) :
    digits n p (x.val + 1) ≠ 0 := by
  intro h
  apply (Implementation.nonzeroVectorEquiv n p x).property
  funext i
  rw [Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate]
  change (digits n p (x.val+1) i : ZMod p) = 0
  rw [congrFun h i]
  simp

theorem tag_range {m r : ℕ} (hm : 0 < m) {z : ℤ}
    (hz : z ∈ (Pilot.CoordinateDraw.model (m,r)).value.support) :
    0 ≤ z ∧ z ≤ (m : ℤ) := by
  rw [Pilot.CoordinateDraw.model_value m r hm] at hz
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  cases i with
  | none => simp [Pilot.CoordinateDraw.tag]
  | some i => have := i.isLt; simp [Pilot.CoordinateDraw.tag]; omega

/-- The frozen search also returns candidate composites. The formula uses
the exact Bézout coefficient of the `ZMod` inverse at every positive modulus. -/
theorem pivot_residue {p d u : ℕ} [NeZero p] (hd : d < p) :
    ((((u : ZMod p) * (d : ZMod p)⁻¹).val : ℕ) : ℤ) =
      ((u : ℤ) * Nat.gcdA d p) % p := by
  have hi : (d : ZMod p)⁻¹ = (Nat.gcdA d p : ZMod p) := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p =>
      change (Nat.gcdA (d : ZMod (p+1)).val (p+1) : ZMod (p+1)) = _
      rw [ZMod.val_natCast_of_lt hd]
  rw [hi, ← Int.cast_natCast u, ← Int.cast_mul, ZMod.val_intCast]

theorem gammaBasis_pivot {n p : ℕ} [NeZero p] (B : RationalBasis n) (u : Fin n → ℕ)
    {j : Fin n} (hj : Model.pivot u = some j) (hd : u j < p) (i k : Fin n) :
    gammaBasis B p u i k =
      if k = j then
        (∑ t : Fin n, B i t * (((u t : ℤ) * Nat.gcdA (u j) p) % p : ℤ)) / p
      else B i k := by
  rw [gammaBasis, hj]
  by_cases hk : k = j
  · simp only [hk, ite_true, Matrix.mulVec, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    rw [← Int.cast_natCast, pivot_residue hd]
  · simp [hk]

theorem row_value {n p : ℕ} [NeZero p] (B : RationalBasis n) (u : Fin n → ℕ)
    {j : Fin n} (hj : Model.pivot u = some j) (hd : u j < p) (i : Fin n)
    (d : Row.Data) (len : d.length = n) (modulus : d.p = p)
    (coefficient : d.coeff = Nat.gcdA (u j) p)
    (row : ∀ t : Fin n, d.entry t.val = B i t)
    (digits : ∀ t : Fin n, d.digit t.val = u t) :
    d.value d.length / (d.p : ℚ) = gammaBasis B p u i j := by
  have hp : 0 < d.p := modulus ▸ (NeZero.pos p)
  rw [Row.Data.value_eq d hp, gammaBasis_pivot B u hj hd, ite_eq_left (rfl : j = j), len]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp [Row.Data.residue, row t, digits t, coefficient, modulus]
  · rw [modulus]

theorem column_value {n : ℕ} (d : Column.Data n) [NeZero d.p]
    (pivot : Model.pivot d.u = some d.pivot) (hd : d.u d.pivot < d.p)
    (coefficient : d.coeff = Nat.gcdA (d.u d.pivot) d.p) :
    d.matrix = gammaBasis d.basis d.p d.u := by
  funext i j
  by_cases eq : j = d.pivot
  · subst j
    have read : d.matrix i d.pivot = (d.row i).value n / (d.p : ℚ) := by
      simp [Column.Data.matrix, Column.Data.entry, i.isLt]
    rw [read]
    exact row_value d.basis d.u pivot hd i (d.row i) rfl rfl coefficient
      (fun t => dite_eq_left t.isLt) (fun t => dite_eq_left t.isLt)
  · rw [gammaBasis_pivot d.basis d.u pivot hd]
    simp [Column.Data.matrix,Column.Data.entry,eq]

private theorem basis_word {n : ℕ} (B : RationalBasis n) (i j : Fin n) {z : ℤ}
    (hz : z ∈ wordsQ (B i j)) : z ∈ wordsB B := by
  apply List.mem_cons_of_mem
  apply List.mem_flatten.mpr
  refine ⟨wordsV (B i), List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
  exact List.mem_flatten.mpr ⟨wordsQ (B i j), List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩

private theorem entry_word {n : ℕ} (g : Model.Gamma n) (i j : Fin n) {z : ℤ}
    (hz : z ∈ wordsQ (g.basis i j)) : z ∈ gammaWords g :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (basis_word g.basis i j hz))

/-- Perform the physical column updates. The output stores consume the word
bound for the Gamma value supported by this call. -/
theorem pivot_matrix_run (a : Input) (d : Column.Data a.n) [NeZero d.p]
    (basis : d.basis = a.B) (pivot : Model.pivot d.u = some d.pivot)
    (hd : d.u d.pivot < d.p) (coefficient : d.coeff = Nat.gcdA (d.u d.pivot) d.p)
    {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell d.p)
    (hg : Except.ok ⟨d.p,d.u,gammaBasis a.B d.p d.u⟩ ∈ (Model.gamma a.B d.p).value.support)
    (bound : GammaWordsBound) {m : Memory} {w : Window} {K : ℕ}
    (cur : Column.Cursor d m 0) (room : Column.Room d w)
    (rowWidths : ∀ i, Row.Widths (d.row i) w K)
    (budget : stdWidth a ≤ w.width) :
    ∃ u k, Kit.Steps w Column.code m u k ∧ k ≤ a.n*(17*a.n+43+30*K.size)+3 ∧
      SameOutside (Column.writes d) m u ∧
      (∀ i j : Fin a.n, u (d.slot i.val j.val) = (gammaBasis a.B d.p d.u i j).num ∧
        u (d.slot i.val j.val+1) = ((gammaBasis a.B d.p d.u i j).den : ℤ)) ∧
      ∀ i : Fin a.n, u (d.digits+i.val) = (d.u i : ℤ) := by
  let g : Model.Gamma a.n := ⟨d.p,d.u,gammaBasis a.B d.p d.u⟩
  have mat : d.matrix = g.basis := by rw [column_value d pivot hd coefficient, basis]
  have size : payloadBits a ≤ (w.env 0).width :=
    (payload_fits_word a).trans (budget.trans (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)))
  have word (i : Fin a.n) (z : ℤ) (hz : z ∈ wordsQ (g.basis i d.pivot)) :
      bits z ≤ (w.env 0).width :=
    ((supported_words bound a he hp hg) z (entry_word g i d.pivot hz)).trans size
  have width : Column.Widths d w K := by
    refine ⟨rowWidths,fun i => ?_,fun i => ?_⟩
    · rw [mat]
      exact word i _ (by simp [wordsQ])
    · rw [mat]
      exact word i ((g.basis i d.pivot).den : ℤ) (by simp [wordsQ])
  obtain ⟨u,k,path,count,frame,after⟩ := Column.run cur room width (NeZero.pos d.p)
  refine ⟨u,k,path,count,frame,fun i j => ?_,after.digits⟩
  change _ = (g.basis i j).num ∧ _ = ((g.basis i j).den : ℤ)
  rw [← mat]
  exact ⟨after.numerator i j,after.denominator i j⟩

/-- The successful continuation consumes a rank already in register 7. -/
def basisCode : Text :=
  .seq Digits.code (.seq Pivot.code (.seq (Layered.block Column.init) Column.code))

def basisWrites {n : ℕ} (d : Column.Data n) :=
  Digits.writes d.digits n ∪ (Pivot.writes ∪ Column.writes d)

structure BasisEntry {n : ℕ} (d : Column.Data n) (w : Window) (x : ℕ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  dim : m 5 = n
  radix : m 6 = d.p
  rank : m 7 = x
  one : m 9 = 1
  zero : m 10 = 0
  digits : m 15 = d.digits
  numerator : ∀ i j : Fin n, m (d.slot i.val j.val) = (d.basis i j).num
  denominator : ∀ i j : Fin n, m (d.slot i.val j.val+1) = ((d.basis i j).den : ℤ)

theorem basis_run (a : Input) (d : Column.Data a.n) [NeZero d.p] {x : ℕ}
    (basis : d.basis = a.B) (vector : d.u = digits a.n d.p x)
    (pivot : Model.pivot d.u = some d.pivot)
    (coefficient : d.coeff = Nat.gcdA (d.u d.pivot) d.p)
    {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell d.p)
    (hg : Except.ok ⟨d.p,d.u,gammaBasis a.B d.p d.u⟩ ∈ (Model.gamma a.B d.p).value.support)
    (bound : GammaWordsBound) {m : Memory} {w : Window} {K : ℕ}
    (init : BasisEntry d w x m) (room : Column.Room d w) (base : d.addr = w.ptr+2)
    (radixWidth : d.p.size ≤ (w.env 0).width) (rankWidth : x.size ≤ (w.env 0).width)
    (rowWidths : d.coeff.natAbs ≤ d.p → ∀ i, Row.Widths (d.row i) w K)
    (width : stdWidth a ≤ w.width) :
    ∃ v k, Kit.Steps w basisCode m v k ∧
      k ≤ a.n*(17*a.n+58+30*K.size)+45+30*d.p.size ∧
      SameOutside (basisWrites d) m v ∧
      (∀ i j : Fin a.n, v (d.slot i.val j.val) = (gammaBasis a.B d.p d.u i j).num ∧
        v (d.slot i.val j.val+1) = ((gammaBasis a.B d.p d.u i j).den : ℤ)) ∧
      ∀ i : Fin a.n, v (d.digits+i.val) = (d.u i : ℤ) := by
  have pos := NeZero.pos d.p
  have high := room.above
  have di := room.disjoint
  have highD : 256 < d.digits := by omega
  have digitLt (i : Fin a.n) : d.u i < d.p := by rw [vector]; apply Nat.mod_lt _ pos
  obtain ⟨u,decodePath,decodeFrame,stored⟩ := Digits.run pos highD room.last radixWidth rankWidth
    init.dim init.radix init.rank init.one init.zero init.digits
  have keep (i : ℕ) (hi : i < 48) : u i = m i := decodeFrame _ (by
    simp [Digits.writes, show ctl = 256 from rfl]
    omega)
  have table : Pivot.Table u d.digits d.u :=
    ⟨(keep _ (by decide)).trans init.zero, (keep _ (by decide)).trans init.one,
      (keep _ (by decide)).trans init.digits, fun i => by rw [vector]; exact stored i⟩
  obtain ⟨s,j,path,count,same,idx,coef,coeffBound⟩ := Pivot.run pivot table
    ((keep _ (by decide)).trans init.radix) highD room.last digitLt radixWidth
  have frame (i : ℕ) (hi : 256 < i) : s i = u i := same _ (by
    simp [Pivot.writes, Pivot.scanWrites, ReduceBasis.Bezout.writes, show ctl = 256 from rfl]
    omega)
  have inputFrame (addr : ℕ) (ha : 256 < addr) (hb : addr < d.digits) : s addr = m addr :=
    (frame _ ha).trans (decodeFrame _ (by
      simp [Digits.writes, show ctl = 256 from rfl]
      omega))
  have original : Column.Packet d s 0 := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      have lo := (Column.slot_bounds d i j).1
      have hi := Column.slot_end d i j
      simpa [Column.Data.entry] using (inputFrame (d.slot i.val j.val) (by omega) (by omega)).trans
        (init.numerator i j)
    · intro i j
      have lo := (Column.slot_bounds d i j).1
      have hi := Column.slot_end d i j
      simpa [Column.Data.entry] using (inputFrame (d.slot i.val j.val+1) (by omega) (by omega)).trans
        (init.denominator i j)
    · intro i
      rw [frame _ (by omega), vector]
      exact stored i
  have c' : s 34 = d.coeff := coef.trans coefficient.symm
  have coeffBudget : d.coeff.natAbs ≤ d.p := c' ▸ coeffBound
  have cb : bits d.coeff ≤ (w.env 0).width :=
    (Nat.size_le_size coeffBudget).trans radixWidth
  obtain ⟨initPath,initFrame,ready⟩ := Column.init_run original room base
    ((same 0 (by decide)).trans ((keep _ (by decide)).trans init.base))
    ((same 5 (by decide)).trans ((keep _ (by decide)).trans init.dim))
    ((same 6 (by decide)).trans ((keep _ (by decide)).trans init.radix))
    ((same 9 (by decide)).trans ((keep _ (by decide)).trans init.one))
    ((same 10 (by decide)).trans ((keep _ (by decide)).trans init.zero))
    ((same 15 (by decide)).trans ((keep _ (by decide)).trans init.digits))
    idx c' cb
  obtain ⟨v,k,column,steps,keepOut,out,digitsOut⟩ := pivot_matrix_run a d basis pivot
    (digitLt d.pivot) coefficient he hp hg bound ready room (rowWidths coeffBudget) width
  refine ⟨v,_,decodePath.seq (path.seq (initPath.seq column)),?_,?_,out,digitsOut⟩
  · have jLt := d.pivot.isLt
    have bits := Nat.size_le_size (digitLt d.pivot).le
    have sum : a.n*(17*a.n+58+30*K.size) = a.n*(17*a.n+43+30*K.size)+15*a.n := by ring
    rw [sum]
    omega
  · exact (decodeFrame.mono Finset.subset_union_left).trans
      ((same.mono (Finset.subset_union_left.trans Finset.subset_union_right)).trans
        ((initFrame.trans keepOut).mono (Finset.subset_union_right.trans Finset.subset_union_right)))

def digitWords {n : ℕ} (g : Model.Gamma n) : List ℤ := List.ofFn (fun i => (g.u i : ℤ))

theorem publish_success (a : Input) {ell : ℚ} {g : Model.Gamma a.n}
    (bound : GammaWordsBound) (scale : ell ∈ scaleGrid a.B a.valid.1) (h : GammaAt a ell g)
    {w : Window} {m : Memory} {ptr : ℕ} (width : stdWidth a ≤ w.width)
    (init : Publish.Input w m ptr g.p (digitWords g) (wordsB g.basis))
    (room : w.ptr+3+(digitWords g).length+(wordsB g.basis).length ≤ ptr)
    (space : ptr+(digitWords g).length ≤ w.hi) :
    ∃ u, Kit.Steps w Publish.code m u
        (8*(wordsB g.basis).length+8*(digitWords g).length+26) ∧
      SameOutside (Kit.footprint w) m u ∧ Kit.PacketData w (answerWords gammaWords (.ok g)) u := by
  have word : payloadBits a ≤ (w.env 0).width :=
    (payload_fits_word a).trans (width.trans (by change w.width ≤ _+_+2; omega))
  exact Publish.run init room space (fun z hz => (bound a ell scale g h z hz).trans word)

end LinftySVP.Layered.Main.Impl.Gamma
