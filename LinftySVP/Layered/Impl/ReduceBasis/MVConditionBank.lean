import LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionRoute

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
open Algorithm Structured Kit ArrayKernel C5

/-- Assign the seven slide controls to holes in the full basic-MV instruction
bank. The inverse half of the permutation is relevant to indirect accesses. -/
def number : ℕ → ℕ
  | 3 => 14 | 4 => 15 | 5 => 16 | 6 => 17 | 7 => 18 | 8 => 19 | 9 => 24
  | 14 => 3 | 15 => 4 | 16 => 5 | 17 => 6 | 18 => 7 | 19 => 8 | 24 => 9 | n => n

theorem high {n : ℕ} (h : 24<n) : number n=n := by unfold number; split <;> omega
theorem twice (n : ℕ) : number (number n)=n := by
  by_cases small : n≤24
  · interval_cases n <;> rfl
  · rw [high (by omega : 24<n),high (by omega : 24<n)]

def slot (i : R) : R := ⟨number i.val,by
  have := i.isLt; unfold number; split <;> omega⟩
def code (t : Text) := t.rename slot

def Aligned (u v : Memory) := ∀ i, v (number i)=u i

theorem Aligned.write {u v : Memory} (h : Aligned u v) (i : ℕ) (z : ℤ) :
    Aligned (u.update i z) (v.update (number i) z) := by
  intro j
  have ne : number j=number i ↔ j=i :=
    ⟨fun e => (twice j).symm.trans ((congrArg number e).trans (twice i)),congrArg number⟩
  simp [Finsupp.update_apply,ne,h j]

/-- Registers holding addresses keep ordinary integers. Only effective
addresses invariant under the permutation can be dereferenced unchanged. -/
def FixedAccess (o : I) (u : Memory) : Prop := match o with
  | .load _ p | .store p _ => number (u p.val).toNat=(u p.val).toNat
  | _ => True

theorem eval_aligned (o : I) (u v : Memory) (h : Aligned u v) (access : FixedAccess o u) (coin : Bool) :
    Aligned ((o.lower bank 0).eval u coin) (((o.rename slot).lower bank 0).eval v coin) := by
  have read (i : R) : v (slot i).val=u i.val := h i.val
  have wr (i : R) (z : ℤ) : Aligned (u.update i.val z) (v.update (slot i).val z) := h.write i.val z
  cases o with
  | load d p =>
    have atPtr := h (u p.val).toNat
    rw [show number (u p.val).toNat=(u p.val).toNat from access] at atPtr
    simpa [Named.Op.rename,Named.Op.lower,bank,Op.eval,read,atPtr] using wr d (u (u p.val).toNat)
  | store p a =>
    have moved := h.write (u p.val).toNat (u a.val)
    rw [show number (u p.val).toNat=(u p.val).toNat from access] at moved
    simpa [Named.Op.rename,Named.Op.lower,bank,Op.eval,read] using moved
  | _ => simp [Named.Op.rename,Named.Op.lower,bank,Op.eval,read,wr]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
