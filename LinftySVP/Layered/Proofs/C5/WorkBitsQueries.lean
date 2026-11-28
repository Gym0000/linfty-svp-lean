import LinftySVP.Layered.Proofs.C5.WorkBitsPower

namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26

/-- Sum the actual counters on a profiled call list. Every child uses the
same incoming-width allowance and the rank bound of its own occurrence. -/
theorem profile_sum {α x p b E j t k} {r : Run α} {o : Oracle} (hx : Large x)
    (pr : Profile r o k (x^p)) (hb : 1 ≤ b) (he : 1 ≤ E)
    (ranks : b^k ≤ E*x^j)
    (child : ∀ {m d} (B : Mat m d), 0 < d → FullColRank B → width B ≤ x^p →
      (o B).work ≤ b^d*(x^p)^t) :
    r.work ≤ E*x^(p+j+p*t+2) := by
  let M := E*x^(j+p*t)
  have each (q : Query) (mem : q ∈ r.calls) : q.ops ≤ M := by
    obtain ⟨pos,rank,full,sz,fee,_⟩ := pr.children q mem
    rw [fee]
    apply (child _ pos full sz).trans
    rw [←pow_mul]
    have le := (Nat.pow_le_pow_right hb rank).trans ranks
    calc b^q.rank*x^(p*t) ≤ (E*x^j)*x^(p*t) := Nat.mul_le_mul_right _ le
      _ = M := by rw [Nat.mul_assoc,←pow_add]
  have sum := sum_queries r.calls M each
  have total : r.work ≤ x^p*(M+1) := by
    calc r.work ≤ r.localOps + r.calls.length*M := Nat.add_le_add_left sum _
      _ ≤ (r.localOps+r.calls.length)*(M+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ pr.admin
  have plus : M+1 ≤ E*(x^(j+p*t)+1) := by dsimp [M]; rw [Nat.mul_add,Nat.mul_one]; omega
  apply total.trans ((Nat.mul_le_mul_left _ plus).trans _)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by cwork_bound hx)

end LinftySVP.Layered.Main.C5.WorkBits
