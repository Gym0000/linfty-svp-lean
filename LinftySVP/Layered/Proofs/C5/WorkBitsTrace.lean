import LinftySVP.Layered.Proofs.C5.Arithmetic

namespace LinftySVP.Layered.Main.C5.Run

/-- A continuation is charged at the output that the left-hand run actually returned. -/
theorem work_bind {α β} (r : Run α) (f : α → Run β) :
    (r >>= f).work = r.work + (f r.out).work := by
  simp only [Bind.bind, Run.work, List.map_append, List.sum_append]
  omega

/-- Each occurrence in the call list contributes its stored counter to the total. -/
theorem recorded_work_le {α} (r : Run α) {q : Query} (hq : q ∈ r.calls) : q.ops ≤ r.work := by
  have h := List.single_le_sum (fun _ _ => Nat.zero_le _) q.ops
    (List.mem_map_of_mem (f := Query.ops) hq)
  exact h.trans (Nat.le_add_left ..)

end LinftySVP.Layered.Main.C5.Run
