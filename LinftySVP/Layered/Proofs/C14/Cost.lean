import LinftySVP.Layered.Proofs.C14.Solver

/-! Bit charges for the same run as the selected value. The finite maxima
below appear only in the proof. The executable loop charges each probe on
its actual digit column and materialised rational product. -/

namespace LinftySVP.Layered.Main.C14

open C5 Model FasterSVP.GDD26 Preprocessing Preprocessing.ClosureB07Polynomial
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

private theorem work_bind {α β} (r : Run α) (f : α → Run β) :
    (r >>= f).work = r.work + (f r.out).work := by
  change r.localOps + (f r.out).localOps + ((r.calls ++ (f r.out).calls).map Query.ops).sum =
    (r.localOps + (r.calls.map Query.ops).sum) + ((f r.out).localOps + ((f r.out).calls.map Query.ops).sum)
  rw [List.map_append, List.sum_append]
  omega

private theorem work_arithmetic {α} (w : ℕ) (v : α) :
    (arithmetic w v).work = arithmeticFee w := by rfl

private theorem fee_mono {a b : ℕ} (h : a ≤ b) : arithmeticFee a ≤ arithmeticFee b := by
  unfold arithmeticFee
  gcongr

private def digitCap (n : ℕ) := Finset.univ.sup (fun c : Code n => width (digitColumn c))

/-- `size_mul_le` specialized to an n-by-one output, with both matrix
headers and all numerator and denominator lengths included. -/
private def packetCap (n t : ℕ) :=
  let h := digitCap n
  h + (n + 1 + ((encNat n).length + (encNat 1).length + n * (2*n + 6*(t+h) + 11)) + 1)

private theorem sample_words_le {n} (A : Mat n n) (t : ℕ) (hw : width A ≤ t) (c : Code n) :
    (sample A c).words ≤ packetCap n t := by
  let D := digitColumn c
  have hd : width D ≤ digitCap n := Finset.le_sup (f := fun u : Code n => width (digitColumn u))
    (Finset.mem_univ c)
  have hA : size A ≤ t := by unfold width at hw; omega
  have hD : size D ≤ digitCap n := by unfold width at hd; omega
  have prod := size_mul_le A D
  simp only [Nat.mul_one] at prod
  have bits : size (A*D) ≤ (encNat n).length + (encNat 1).length +
      n * (2*n + 6*(t+digitCap n) + 11) := prod.trans (by gcongr)
  change width D + width (matrixView (A * D)).read ≤ packetCap n t
  rw [C5.ArithmeticProof.matRead]
  dsimp only [packetCap]
  change width D + (n+1+size (A*D)+1) ≤ _
  omega

private def probeCap (n t : ℕ) := t + (count n).size + packetCap n t + packetCap n t + 1

private theorem probeCap_affine (n t : ℕ) :
    probeCap n t = probeCap n 0 + (1 + 12*n)*t := by
  unfold probeCap packetCap
  ring

private theorem visit_work_le {n} (A : Mat n n) {t : ℕ} (hw : width A ≤ t) (a b : Code n) :
    (visit A a b).work ≤ arithmeticFee (probeCap n t) := by
  unfold visit
  rw [work_arithmetic]
  apply fee_mono
  unfold probeCap
  have := sample_words_le A t hw a
  have := sample_words_le A t hw b
  omega

private theorem finish_work_le {n} (A : Mat n n) {t : ℕ} (hw : width A ≤ t) (a : Code n) :
    (finish A a).work ≤ arithmeticFee (probeCap n t) := by
  unfold finish
  rw [work_arithmetic]
  apply fee_mono
  unfold probeCap
  have := sample_words_le A t hw a
  omega

private theorem scanFrom_work_le {n} (A : Mat n n) (k : ℕ) (hk : k ≤ count n)
    (state : Run (Code n)) {t : ℕ} (hw : width A ≤ t) :
    (scanFrom A k hk state).work ≤ state.work + k * arithmeticFee (probeCap n t) + 1 := by
  induction k generalizing state with
  | zero =>
    simp only [scanFrom, Run.work, Nat.zero_mul, Nat.add_zero]
    omega
  | succ k ih =>
    let c : Code n := ⟨k,hk⟩
    let next := state >>= fun a => visit A a c
    change (scanFrom A k (by omega) next).work ≤ _
    have charged : next.work = state.work + (visit A state.out c).work :=
      work_bind state (fun a => visit A a c)
    have step := visit_work_le A hw state.out c
    have rest := ih (by omega) next
    rw [charged] at rest
    rw [Nat.succ_mul]
    omega

/-- Exactly k nonterminal visits and one exit are charged. -/
private theorem scan_work_le {n} (A : Mat n n) (k : ℕ) (hk : k ≤ count n) (a : Code n)
    {t : ℕ} (hw : width A ≤ t) :
    (scan A k hk a).work ≤ k * arithmeticFee (probeCap n t) + 1 := by
  have h := scanFrom_work_le A k hk (pure a) hw
  rw [show (pure a : Run (Code n)).work = 0 from rfl, Nat.zero_add] at h
  exact h

private def setupWidth {n} (B : RationalBasis n) :=
  width B + width (intMatrixRat (lll B).out) + width (applyChange B (lll B).out)

/-- LLL and every subsequent local charge in the original composed run. -/
private theorem runSmall_work_le {n} (B : RationalBasis n) :
    (runSmall B).work ≤ (lll B).work + (count n + 2) * arithmeticFee (probeCap n (setupWidth B)) + 1 := by
  let A := applyChange B (lll B).out
  let t := setupWidth B
  have hw : width A ≤ t := by dsimp [A,t,setupWidth]; omega
  let fee := arithmeticFee (probeCap n t)
  have setup : arithmeticFee (t + (count n).size + 1) ≤ fee := by
    apply fee_mono
    dsimp only [probeCap]
    omega
  have loop := scan_work_le A (count n) le_rfl (seed n) hw
  have done := finish_work_le A hw (scan A (count n) le_rfl (seed n)).out
  unfold runSmall
  simp only [C5.ArithmeticProof.matRead, work_bind, work_arithmetic]
  change (lll B).work + (arithmeticFee (t + (count n).size + 1) +
    ((scan A (count n) le_rfl (seed n)).work + (finish A (scan A (count n) le_rfl (seed n)).out).work)) ≤
    (lll B).work + (count n + 2)*fee + 1
  change (scan A (count n) le_rfl (seed n)).work ≤ count n*fee + 1 at loop
  change (finish A (scan A (count n) le_rfl (seed n)).out).work ≤ fee at done
  rw [Nat.add_mul]
  omega

private abbrev SmallInput (N : ℕ) := {a : Input // a.n < N}
private abbrev inputArgument {N} (x : SmallInput N) := x.val.X

/-- A dimension-only expression has one finite uniform majorant at the
image's cutoff, chosen before any input in the small branch. -/
private theorem dimension_poly (N : ℕ) (f : ℕ → ℕ) :
    Poly (inputArgument (N := N)) (fun x => f x.val.n) :=
  (Poly.constant ((Finset.range N).sup f)).mono (fun x => Finset.le_sup
    (f := f) (Finset.mem_range.mpr x.property))

private theorem work_poly (N : ℕ) :
    Poly (inputArgument (N := N)) (fun x => (runSmall x.val.B).work) := by
  let X := inputArgument (N := N)
  have pos (x : SmallInput N) : 1 ≤ X x := x.val.positive
  have orig : Poly X (fun x => width x.val.B) := by
    refine ⟨2,1,fun x => ?_⟩
    change x.val.n + x.val.n + x.val.S + 1 ≤ 2*(x.val.n + x.val.S + 1)^1
    rw [pow_one]
    omega
  obtain ⟨C,e,h⟩ := lll_bits_work
  let total (x : SmallInput N) := (lll x.val.B).work + (lll x.val.B).peak +
    width (intMatrixRat (lll x.val.B).out) + width (applyChange x.val.B (lll x.val.B).out)
  have totalPoly : Poly X total := ((Poly.constant C).mul (orig.pow e)).mono (fun x =>
    h x.val.B (Matrix.linearIndependent_cols_of_det_ne_zero x.val.valid.2))
  have lllPoly : Poly X (fun x => (lll x.val.B).work) := totalPoly.mono (by
    intro x
    unfold total
    omega)
  have setupPoly : Poly X (fun x => setupWidth x.val.B) := (orig.add pos totalPoly).mono (by
    intro x
    dsimp only [setupWidth,total]
    omega)
  have wordsPoly : Poly X (fun x => probeCap x.val.n (setupWidth x.val.B)) :=
    ((dimension_poly N (fun n => probeCap n 0)).add pos
      ((dimension_poly N (fun n => 1 + 12*n)).mul setupPoly)).mono (fun x =>
        (probeCap_affine _ _).le)
  have feePoly : Poly X (fun x => arithmeticFee (probeCap x.val.n (setupWidth x.val.B))) :=
    (Poly.constant 64).mul ((wordsPoly.add pos (Poly.constant 2)).pow 8)
  exact ((lllPoly.add pos ((dimension_poly N (fun n => count n + 2)).mul feePoly)).add pos
    (Poly.constant 1)).mono (fun x => runSmall_work_le x.val.B)

/-- The entire charged run is polynomial in the original input at each
fixed cutoff. Its coefficient and degree are uniform across all small inputs. -/
theorem fixed_work (N : ℕ) :
    ∃ C k : ℕ, ∀ a : Input, a.n < N → (runSmall a.B).work ≤ C * a.X^k := by
  obtain ⟨C,k,bound⟩ := work_poly N
  exact ⟨C,k,fun a ha => bound ⟨a,ha⟩⟩

/-- The frozen cost field, at the same image as `smallCorrect`. -/
theorem smallCost (other : Image) : SmallCost (withSmall other) := by
  obtain ⟨C,k,bound⟩ := fixed_work other.cutoff.value
  refine ⟨C,k,fun a ha => (bound a ha).trans ?_⟩
  exact Nat.mul_le_mul_right (a.X^k) (Nat.le_mul_of_pos_right C (pow_pos (by decide) a.n))

end LinftySVP.Layered.Main.C14
