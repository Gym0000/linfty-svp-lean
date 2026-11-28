import LinftySVP.Layered.Impl.ReduceBasis.SizeContract

/-! Tail-recursive control law used by the array implementation. The working
matrix is the current basis, and integer change columns are swapped directly.
The two counters accumulate the frozen arithmetic units and peak. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open C5 Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def swap {α m d} (A : Fin m → Fin d → α) (i j : Fin d) := fun r k => A r (Equiv.swap i j k)

theorem combine_swap {d} (U : Change d) (i j : Fin d) :
    combine U (swapCols i j)=swap U i j := by
  funext r k
  simp [combine,swapCols,swap,Matrix.mul_apply,Finset.sum_ite_eq',mul_ite]

theorem apply_swap {m d} (B : Mat m d) (U : Change d) (i j : Fin d) :
    applyChange B (swap U i j)=swap (applyChange B U) i j := by
  funext r k; rfl

theorem apply_combine {m d} (B : Mat m d) (U R : Change d) :
    applyChange B (combine U R)= applyChange (applyChange B U) R := by
  rw [applyChange_eq,applyChange_eq,applyChange_eq,combine]
  have cast : intMatrixRat (U*R)=intMatrixRat U*intMatrixRat R := by
    ext i j; simp [intMatrixRat,Matrix.mul_apply]
  rw [cast,Matrix.mul_assoc]

theorem preservedGS {m d} (A : Mat m d) (r : ℕ) :
    rationalGS (reduceSuffix A r)=rationalGS A := by
  funext j; apply toE_injective
  rw [rationalGS_spec,rationalGS_spec,reduceSuffix_gs]

def chargeWidth {m d} (B A C : Mat m d) (V : Change d) := width B+width A+width C+width (intMatrixRat V)

def tailLoop {m d} (B : Mat m d) : ℕ → Mat m d → Change d → ℕ → ℕ → Run (Change d)
  | 0, _, U, ops, peak => ⟨U,ops+1,[],peak⟩
  | k+1, A, U, ops, peak =>
    let C := reduceSuffix A 0
    let V := combine U (sizeReductionChange A 0)
    let w := chargeWidth B A C V
    match badPair C with
    | none => ⟨V,ops+arithmeticFee w,[],max peak w⟩
    | some (i,j) => tailLoop B k (swap C i j) (swap V i j) (ops+arithmeticFee w) (max peak w)

def carry {α} (ops peak : ℕ) (x : Run α) : Run α := ⟨x.out,ops+x.localOps,x.calls,max peak x.peak⟩

theorem tailLoop_eq {m d} (B : Mat m d) (fuel : ℕ) (U : Change d) (ops peak : ℕ) :
    tailLoop B fuel (applyChange B U) U ops peak = carry ops peak (lllLoop B fuel U) := by
  induction fuel generalizing U ops peak with
  | zero => simp [tailLoop,lllLoop,paid,carry]
  | succ k ih =>
    let A := applyChange B U
    let R := sizeReductionChange A 0
    let V := combine U R
    let C := reduceSuffix A 0
    let w := chargeWidth B A C V
    have ev : applyChange B V=C := apply_combine B U R
    have step : lllLoop B (k+1) U = carry (arithmeticFee w) w (match badPair C with
        | none => pure V | some (i,j) => lllLoop B k (combine V (swapCols i j))) := by
      have spec : lllLoop B (k+1) U = carry (arithmeticFee (chargeWidth B A (applyChange B V) V))
        (chargeWidth B A (applyChange B V) V) (match badPair (applyChange B V) with
           | none => pure V | some (i,j) => lllLoop B k (combine V (swapCols i j))) := by
        simp only [lllLoop,C5.ArithmeticProof.matRead,Bind.bind,arithmetic,List.nil_append]
        rfl
      rw [ev] at spec
      exact spec
    rw [step,tailLoop]
    change (match badPair C with
      | none => (⟨V,ops+arithmeticFee w,[],max peak w⟩ : Run (Change d))
      | some (i,j) => tailLoop B k (swap C i j) (swap V i j) (ops+arithmeticFee w) (max peak w))=_
    cases f : badPair C with
    | none =>
      change (⟨V,ops+arithmeticFee w,[],max peak w⟩ : Run (Change d)) = ⟨V,ops+(arithmeticFee w+0),[],max peak (max w 0)⟩
      simp
    | some pair =>
      obtain ⟨i,j⟩ := pair
      have mat : swap C i j=applyChange B (swap V i j) := by rw [apply_swap,ev]
      change tailLoop B k (swap C i j) (swap V i j) (ops+arithmeticFee w) (max peak w) =
        carry ops peak (carry (arithmeticFee w) w (lllLoop B k (combine V (swapCols i j))))
      rw [mat,ih (swap V i j) (ops+arithmeticFee w) (max peak w),combine_swap V i j]
      simp [carry,Nat.add_assoc,max_assoc]

def initialFuel {m d} (B : Mat m d) := 4*((lllPotential (denominator B) B).num.natAbs.size+1)
def initialWidth {m d} (B : Mat m d) := width B+(lllPotential (denominator B) B).num.natAbs.size

theorem fromBasis_eq {m d} (B : Mat m d) :
    tailLoop B (initialFuel B) B 1 (arithmeticFee (initialWidth B)) (initialWidth B)=lll B := by
  have unit : applyChange B 1=B := by simp [intMatrixRat]
  calc
    _ = carry (arithmeticFee (initialWidth B)) (initialWidth B) (lllLoop B (initialFuel B) 1) := by
      simpa only [unit] using tailLoop_eq B (initialFuel B) 1 (arithmeticFee (initialWidth B)) (initialWidth B)
    _ = _ := rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
