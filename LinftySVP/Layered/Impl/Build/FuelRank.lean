import LinftySVP.Layered.Impl.Build.ReturnFuel

/-! The least represented rank is a strictly decreasing physical-memory rank. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Fuel
open Algorithm Structured Model Kit Compose
open scoped Classical
variable {x : Ctx}

private def Represents (F : Node x.a.n → Memory → Prop) (m : Memory) (n : ℕ) : Prop :=
  ∃ σ, Ready (x := x) F σ m ∧ rank σ = n

private def measure (F : Node x.a.n → Memory → Prop) (m : Memory) : ℕ :=
  if h : ∃ n, Represents (x := x) F m n then Nat.find h else 0

private theorem zero_measure {F : Node x.a.n → Memory → Prop} {m : Memory} (zero : m 4 = 0) :
    measure (x := x) F m = 0 := by
  have no : ¬∃ n, Represents (x := x) F m n := by
    rintro ⟨_,_,⟨_,_,one⟩,_⟩; omega
  simp [measure,no]

private theorem represented_le {F : Node x.a.n → Memory → Prop} {σ m} (ready : Ready (x := x) F σ m) :
    measure (x := x) F m ≤ rank σ := by
  have h : Represents (x := x) F m (rank σ) := ⟨σ,ready,rfl⟩
  unfold measure; rw [dite_eq_left (show ∃ n, Represents (x := x) F m n from ⟨_,h⟩)]
  exact Nat.find_min' _ h

private theorem positive (σ : Node x.a.n) : 0 < rank σ := by
  have work (k : ℕ) : 0 < visits k := by cases k <;> simp [visits]
  unfold rank
  cases σ.top <;> dsimp only <;> first | omega | exact Nat.add_pos_left (work _) _

end LinftySVP.Layered.Main.Impl.Build.Fuel
