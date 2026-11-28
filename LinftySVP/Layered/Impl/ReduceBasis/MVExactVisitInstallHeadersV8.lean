import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallRangesV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitSliceV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel VisitAccess
attribute [local irreducible] chart program

private def destSmall : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
    | .load d _ | .randBit d => decide (d ≤ 256)
  | _ => true

private theorem smallDests : program.all destSmall=true := by decide +kernel
private def staysLate (pc : ℕ) (o : Instr) :=
  decide (pc < 7867) || allowsTarget (fun q => decide (7867 ≤ q)) pc o
private theorem lateEdges : verifyRows staysLate 0 program=true := by decide +kernel

def Saved (fp i : ℕ) := (257 < i ∧ i < fp) ∨ i=fp+1 ∨ i=fp+4 ∨ i=fp+10

private theorem stable {pc o u fp} (hp : 257 < fp) (access : AccessAt fp pc u o) (direct : destSmall o=true)
    (early : pc < 7867) {i} (key : Saved fp i) : (o.exec pc u).2 i=u i := by
  have high : 256 < i := by unfold Saved at key; omega
  cases o <;> try rfl
  case store a b =>
    change (u.update (u a).toNat (u b)) i=u i
    have neq : i ≠ (u a).toNat := by
      unfold Saved at key
      rcases access with ⟨n,lt,one,four,ten,eq⟩ | tall | ⟨atEnd,_⟩ <;> omega
    simp [Finsupp.update_apply,neq]
  all_goals simp only [destSmall,decide_eq_true_eq] at direct
  all_goals simp [FasterSVP.RAM.Instr.exec,Finsupp.update_apply,show ∀ d, d ≤ 256 → i ≠ d by omega,direct]

theorem savedBeforeCopy {fp} (hp : 257 < fp) {u : Memory} (h : (chart 0).TrueAt fp u) {k z}
    (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) (early : z.pc < 7867) {i} (key : Saved fp i) :
    z.mem i=u i := by
  apply invariant (P := program) (I := fun pc m => pc < 7867 → m i=u i) quiet (s := (⟨0,u,false,0,0⟩ : State)) (fun _ => rfl) _ k z reach early
  intro j a ha _ before o fetch next
  have guard : staysLate a.pc o=true := by simpa using atFetch program lateEdges fetch
  have old : a.pc < 7867 := by
    rcases Bool.or_eq_true_iff.mp guard with lo|edge
    · exact of_decide_eq_true lo
    · have late : 7867 ≤ (o.exec a.pc a.mem).1 := of_decide_eq_true (actualTarget edge a.mem); omega
  exact (stable hp (dataAt hp (atState hp h ha) fetch) ((List.all_eq_true.mp smallDests) o (List.mem_of_getElem? fetch)) old key).trans
    (before old)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
