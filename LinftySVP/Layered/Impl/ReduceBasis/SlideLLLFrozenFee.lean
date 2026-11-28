import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLArrayFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost LLL Preprocessing FasterSVP.GDD26

/-- An improving pass pays its two physical swap loops from the same width
charge, retaining the balance for its measured arithmetic. -/
theorem swapReserve {m d} (B A : Mat m d) (U : Change d) :
    swapFee m d+4 ≤ arithmeticFee (chargeWidth B A (reduceSuffix A 0) (updated A U)) := by
  let w := chargeWidth B A (reduceSuffix A 0) (updated A U)
  have dim : m+d≤w := by dsimp [w,chargeWidth,C5.width]; omega
  have grow : w+2≤(w+2)^8 := Nat.le_self_pow (by decide) _
  change swapFee m d+4 ≤ 64*(w+2)^8
  unfold swapFee; omega

theorem startReserve {m d} (B : Mat m d) : 31 ≤ arithmeticFee (initialWidth B) := by
  unfold arithmeticFee
  have high := Nat.one_le_pow 8 (initialWidth B+2) (by omega)
  omega

/-- Numerical leaves remaining after all control, swaps and exhaustion have
been allocated. Only the taken branch and its actual next working basis occur. -/
def Passes {m d p} (hp : 257<p) (B : Mat m d) : ℕ → Mat m d → Change d → ℕ → ℕ → Prop
  | 0,_,_,_,_ => True
  | n+1,A,U,ops,pk =>
    let C := reduceSuffix A 0
    let V := updated A U
    let w := chargeWidth B A C V
    let j := passSteps hp B A U n ops pk
    match badPair C with
    | none => j ≤ arithmeticFee w-12
    | some (i,k) => j ≤ arithmeticFee w-(4+swapFee m d) ∧
        Passes hp B n (swap C i k) (swap V i k) (ops+arithmeticFee w) (max pk w)

theorem settledLoop {m d p} (hp : 257<p) (B : Mat m d) (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ)
    (funds : Passes hp B n A U ops pk) :
    ops+iterations hp B n A U ops pk ≤ (tailLoop B n A U ops pk).localOps+2 := by
  induction n generalizing A U ops pk with
  | zero => simp [iterations,tailLoop,Nat.add_assoc]
  | succ n ih =>
    let C := reduceSuffix A 0
    let V := updated A U
    let w := chargeWidth B A C V
    let e := arithmeticFee w
    have room : swapFee m d+4 ≤ e := swapReserve B A U
    have small : 12 ≤ e := by unfold swapFee at room; omega
    cases hit : badPair C with
    | none =>
      simp only [Passes,show badPair (reduceSuffix A 0)=none from hit] at funds
      simp only [iterations,tailLoop,show badPair (reduceSuffix A 0)=none from hit]
      change passSteps hp B A U n ops pk ≤ e-12 at funds
      change ops+(passSteps hp B A U n ops pk+12) ≤ ops+e+2
      omega
    | some pair =>
      obtain ⟨i,k⟩ := pair
      simp only [Passes,show badPair (reduceSuffix A 0)=some (i,k) from hit] at funds
      obtain ⟨pay,next⟩ := funds
      have tail := ih (swap C i k) (swap V i k) (ops+e) (max pk w) next
      simp only [iterations,tailLoop,show badPair (reduceSuffix A 0)=some (i,k) from hit]
      change passSteps hp B A U n ops pk ≤ e-(4+swapFee m d) at pay
      change ops+(passSteps hp B A U n ops pk+4+swapFee m d+iterations hp B n (swap C i k) (swap V i k) (ops+e) (max pk w)) ≤
        (tailLoop B n (swap C i k) (swap V i k) (ops+e) (max pk w)).localOps+2
      omega

def Numerical {m d p} (hp : 257<p) (B : Mat m d) :=
  kernelSteps (startPath hp (fun _ => none) B) ≤ arithmeticFee (initialWidth B)-31 ∧
    Passes hp B (initialFuel B) B 1 (arithmeticFee (initialWidth B)) (initialWidth B)

theorem settled {m d p} (hp : 257<p) (B : Mat m d) (funds : Numerical hp B) : arraySteps hp B ≤ (lll B).work := by
  obtain ⟨initial,passes⟩ := funds
  have enough := startReserve B
  have all := settledLoop hp B _ _ _ _ _ passes
  rw [fromBasis_eq] at all
  have same : (lll B).work=(lll B).localOps := by simp [Run.work,LLL.calls_nil]
  rw [same]; unfold arraySteps; omega

theorem paidFromPasses {m d p} (hp : 257<p) (B : Mat m d) (funds : Numerical hp B) :
    let l := LLL.layout p m d hp (fun _ => none)
    Paid LLL.arrayCode (LLL.owned p m d) (Represents (l.store (basicHeaders p m d) (bare B).grid))
      (fun v => LLL.decode p m d v=C5.lll B) (lll B).work :=
  (arrayPaid hp B).widen (fun _ h => h) (fun _ h => h) (settled hp B funds)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
