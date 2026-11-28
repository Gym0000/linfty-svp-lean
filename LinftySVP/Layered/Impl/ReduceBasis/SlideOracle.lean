import LinftySVP.Layered.Impl.ReduceBasis.MVConditionPort

/-! A slide query receives the dense basis in the MV entry layout. The caller
can copy its answer and record the child work without traversing nested queries.
The provider may borrow its own result buffer until the next call. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracle
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)

def answerPtr : ℕ := 146
def totalWork : ℕ := 218

def answer (u : Memory) (d : ℕ) : Coeff d :=
  let p := (u answerPtr).toNat
  fun i => if p = 0 then 0 else u (p+i.val)

def decode (u : Memory) (d : ℕ) : Run (Coeff d) :=
  let p := (u MV.ConditionPort.queriesPtr).toNat
  ⟨answer u d, (u MV.ledger.val).toNat,
    (List.range (u MV.ConditionPort.queriesLen).toNat).map
      (fun j => MV.ConditionPort.readQuery u (p+5*j)), (u MV.peak.val).toNat⟩

/-- A nonzero answer pointer refers to a contiguous d-word result in the
provider's part of the heap. A null pointer represents the zero vector. -/
def Borrow (a : MVTrace.Area) (d : ℕ) (v : Memory) : Prop :=
  v answerPtr = 0 ∨ ∃ n : ℕ, v answerPtr = (n : ℤ) ∧ 0 < n ∧ a.lo ≤ n ∧ n+d ≤ a.hi

structure Interface (o : Oracle) where
  code : Text
  area : ℕ → ℕ → ℕ → MVTrace.Area
  budget : ∀ {m d}, ℕ → Mat m d → Budget
  heap : ∀ {p m d}, 257 < p → p+2*m*d ≤ (area p m d).lo
  returns : ∀ {m d} (p : ℕ) (B : Mat m d), 257 < p →
    ∀ w, (budget p B).fits w → ∀ u : Memory, Represents (facts (MV.Rank.seed p B)) u →
    ∃ v j, Steps w code u v j ∧ j ≤ (budget p B).steps ∧ j ≤ (query o B).work ∧
      SameOutside (area p m d).cells u v ∧ Borrow (area p m d) d v ∧
      decode v d = o B ∧ v totalWork = ((o B).work : ℤ) ∧ v MV.peak.val = ((o B).peak : ℤ)

/-- A child contributes one query record, regardless of how many children
the oracle itself called. Only this record's work is charged by the parent. -/
theorem query_fields (o : Oracle) {m d} (B : Mat m d) :
    let r := o B
    (query o B).out = r.out ∧
    (query o B).calls = [⟨m,d,B,r.out,r.work⟩] ∧
    (query o B).work = arithmeticFee (width B + zwidth r.out) + r.work ∧
    (query o B).peak = max r.peak (width B + zwidth r.out) := by
  simp [query,Run.work]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracle
