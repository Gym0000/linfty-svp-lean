import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support

/-! The LLL array kernel as a bounded path. The actual run is the frozen
`tailLoop` recursion; its states are the `Visit`s below (initial fuel, then
one state after every taken swap). The obligations are the bounded versions of
`LLL.startPath`, `LLL.chargedPath`, `LLL.stopPath` and `LLL.hitPath` on the
visited states only; the descriptor prefix and the whole loop control are
proved here. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

/-- The states `(fuel, A, U, ops, peak)` reached by the frozen LLL loop. -/
inductive Visit {m d : ℕ} (B : Mat m d) : ℕ → Mat m d → Change d → ℕ → ℕ → Prop where
  | start : Visit B (LLL.initialFuel B) B 1 (arithmeticFee (LLL.initialWidth B)) (LLL.initialWidth B)
  | swap {n : ℕ} {A : Mat m d} {U : Change d} {ops pk : ℕ} {i j : Fin d} :
      Visit B (n+1) A U ops pk → badPair (reduceSuffix A 0)=some (i,j) →
      Visit B n (LLL.swap (reduceSuffix A 0) i j) (LLL.swap (LLL.updated A U) i j)
        (ops+arithmeticFee (LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)))
        (max pk (LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)))

theorem Visit.fuel_le {m d : ℕ} {B : Mat m d} {n : ℕ} {A : Mat m d} {U : Change d} {ops pk : ℕ}
    (v : Visit B n A U ops pk) : n ≤ LLL.initialFuel B := by
  induction v with
  | start => exact le_rfl
  | swap _ _ ih => omega

/-- Bounded versions of the four LLL sub-paths on the visited states.
`L` is the canonical LLL arena at `p` with empty background. -/
structure LLLParts (T X p m d : ℕ) (hp : 257<p) (B : Mat m d) : Prop where
  start : TPath T X LLL.startCode
    ((LLL.layout p m d hp (fun _ => none)).store (LLL.headers p m d) (LLL.bare B).grid)
    ((LLL.layout p m d hp (fun _ => none)).store
      (LLL.active p m d (LLL.initialFuel B) (arithmeticFee (LLL.initialWidth B)+1) (LLL.initialWidth B) (C5.width B))
      (LLL.initialData B 1).grid)
  pass : ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B (n+1) A U ops pk →
    let C := reduceSuffix A 0
    let w := LLL.chargeWidth B A C (LLL.updated A U)
    TPath T X LLL.chargedIteration
      ((LLL.layout p m d hp (fun _ => none)).store (LLL.active p m d (n+1) (ops+1) pk (C5.width B))
        (LLL.initialData A U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.tagged (LLL.active p m d (n+1) (ops+arithmeticFee w+1) (max pk w) (C5.width B)) (LLLCache.tagValue C))
        (LLL.reducedData A U).grid)
  stop : ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B (n+1) A U ops pk →
    badPair (reduceSuffix A 0)=none →
    let C := reduceSuffix A 0
    let w := LLL.chargeWidth B A C (LLL.updated A U)
    TPath T X LLL.onStop
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.tagged (LLL.active p m d (n+1) (ops+arithmeticFee w+1) (max pk w) (C5.width B)) 0)
        (LLL.reducedData A U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.active p m d 0 (ops+arithmeticFee w) (max pk w) (C5.width B)) (LLL.onlyU (LLL.updated A U)))
  hit : ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ) (i j : Fin d), Visit B (n+1) A U ops pk →
    badPair (reduceSuffix A 0)=some (i,j) →
    let C := reduceSuffix A 0
    let w := LLL.chargeWidth B A C (LLL.updated A U)
    TPath T X LLL.onHit
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.tagged (LLL.active p m d (n+1) (ops+arithmeticFee w+1) (max pk w) (C5.width B)) (LLLCache.tagValue C))
        (LLL.reducedData A U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.active p m d n (ops+arithmeticFee w+1) (max pk w) (C5.width B))
        (LLL.initialData (LLL.swap C i j) (LLL.swap (LLL.updated A U) i j)).grid)

theorem tag_le {m d : ℕ} (C : Mat m d) : LLLCache.tagValue C ≤ d := by
  unfold LLLCache.tagValue
  cases h : badPair C with
  | none => simp
  | some pair => obtain ⟨i,j⟩ := pair; simp only [Option.map_some,Option.getD_some]; omega

theorem limit_bounds {p m d T : ℕ} (hp : 257<p) (lim : LLL.limit p m d ≤ T) : 257 ≤ T ∧ d+1 ≤ T := by
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
