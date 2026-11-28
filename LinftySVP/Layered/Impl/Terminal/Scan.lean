import LinftySVP.Layered.Main.Interface

/-! Exact report-prefix accounting for C10, including the failed guard attempt. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model

/-- Number of successful guards before completion or the first refused report. -/
def admitted (fee : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, left => if fee ≤ left then admitted fee n (left-fee) + 1 else 0

/-- A refused report is visited and charged, but never reaches the updater. -/
def scanCharge (fee count done : ℕ) :=
  2*fee*(done + if done < count then 1 else 0) + 3

def applyPair {n : ℕ} {B : RationalBasis n} (best : Candidate B) (p : Vec n × Vec n) :=
  update best (p.1-p.2)

def prefixResult {n : ℕ} {B : RationalBasis n} (ps : List (Vec n × Vec n))
    (done : ℕ) (best : Candidate B) : SearchResult B :=
  ⟨(ps.take done).foldl applyPair best, if done < ps.length then some .work else none⟩

theorem terminalScan_eq {n : ℕ} {B : RationalBasis n} (fee : ℕ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (best : Candidate B) :
    let done := admitted fee ps.length left
    terminalScan fee ps left best = costed (scanCharge fee ps.length done) (prefixResult ps done best) := by
  induction ps generalizing left best with
  | nil => simp [terminalScan, admitted, scanCharge, prefixResult]
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    dsimp only
    simp only [List.length_cons, admitted, terminalScan, guardWork_def]
    by_cases h : fee ≤ left
    · simp only [ite_eq_left h]
      rw [ih]
      simp only [scanCharge, prefixResult, List.length_cons, List.take_succ_cons, List.foldl_cons,
        Nat.add_lt_add_iff_right, applyPair, costed, Comp.pay_pay]
      congr 1
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      simp [scanCharge, prefixResult]

end LinftySVP.Layered.Main.Impl.Terminal
