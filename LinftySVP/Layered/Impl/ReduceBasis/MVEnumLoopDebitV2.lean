import LinftySVP.Layered.Impl.ReduceBasis.MVEnumPopsPaidV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumNeighborDebitV2
import LinftySVP.Layered.Proofs.C5.WorkBitsTrace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26

/-- The left side puts every frozen pop debit back before adding the selected
physical pop counts on the right. No relaxation is paid by an unrelated pop. -/
theorem repeat_debit {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (k : ℕ) (A : Table d) (cap : A.size=n) (tab : Slots.At A tb a) (ops pk : ℕ)
    (fuel : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    Executed.count repeatText a+popDebits B V t (k+1) A ≤ popInstructions (k+1) a+
      (enumerateLoop B V t (k+1) A).work+3+(24+11*d)*(k+1) :=
  (repeat_accounts h k A cap tab ops pk fuel cash).2.2

theorem populated_loop_debit {m d B t V p s tp vp zp dp tb a} (h : @Frame m d B t V p s tp vp zp dp tb (2^d) a)
    (rk : FullColRank B) (facets : Facets B V) (z : Coeff d) (seed : InCell B 1 (t+position B z))
    (ops pk : ℕ) (fuel : a remaining.val=((2^d : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    let N := 2^d
    let A := (Array.replicate N (none : Option (Coeff d × Bool))).setIfInBounds (parity z) (some (z,true))
    Slots.At A tb a → Executed.count loop a ≤ (enumerateLoop B V t N A).work+4+(24+11*d)*N := by
  intro N A tab
  have pos : 0<N := Nat.two_pow_pos _
  have eq : N-1+1=N := by omega
  have sz : A.size=N := by simp [A]
  have pay := (populated_pops_paid h rk facets z seed ops pk fuel cash tab).1
  have initial : a remaining.val=((N-1+1 : ℕ) : ℤ) := by rw [eq]; exact fuel
  have spent := repeat_debit h (N-1) A sz tab ops pk initial cash
  rw [eq] at spent
  obtain ⟨u,path,_,_,_,_⟩ := repeat_path h (N-1) A sz tab ops pk initial cash
  change Executed.count (.ifPos remaining repeatText (op (inc ledger))) a≤_
  rw [Executed.yes (by (rw [fuel]; positivity)) path]
  change popInstructions N a≤popDebits B V t N A at pay
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
