import LinftySVP.Layered.Impl.ReduceBasis.TopFillCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern

def ArithWords (X : ℕ) (h : Headers) : Arith → Prop
  | .lit _ z => bits z≤X
  | .add _ x y | .sub _ x y | .mul _ x y | .div _ x y =>
    bits ((h x).getD 0)≤X ∧ bits ((h y).getD 0)≤X

def ArithWidths (X : ℕ) : List Arith → Headers → Prop
  | [], _ => True
  | o::os,h => ArithWords X h o ∧ ArithWidths X os (o.update h)

theorem arithB {K} (l : Layout K) (a : Grid K) (ops : List Arith) (h : Headers) (ok : defined ops h) {T X : ℕ} (hT : 257≤T) (wide : ArithWidths X ops h) :
    BPath T X (arithmetic ops) (l.store h a) (l.store (result ops h) a) ops.length := by
  induction ops generalizing h with
  | nil => exact BPath.skip _
  | cons o os ih =>
    have read : (access (l.store h a) o.op).ready (l.store h a) := by
      have ready := ok.1
      cases o <;> simp_all [Arith.ready,Arith.op,Access.ready,access,access.bin,word,Option.isSome_iff_exists]
      all_goals obtain ⟨⟨v,hv⟩,⟨z,hz⟩⟩ := ready; simp [hv,hz]
    have det : ∀ d, o.op.lower bank 0≠.fairBit d := by cases o <;> simp [Arith.op,Named.Op.lower]
    let fst := atom (l.store h a) o.op det read
    have transfer : after (l.store h a) o.op=l.store (o.update h) a := by
      rw [Arith.update,l.setPort]; cases o <;> simp [Arith.op,Arith.dst,Arith.val,after,access,access.bin,word]
    have bd : Bd fst.budget 1 T X := by
      apply atom_bd det read _ _ (by omega)
      · cases o <;> simp [Arith.op,access,access.bin] <;> intros <;> omega
      · have widths := wide.1
        cases o <;> simpa [ArithWords,Arith.op,access,access.bin,word] using widths
    have first : BPath T X (.atom o.op) (l.store h a) (l.store (o.update h) a) 1 :=
      by rw [← transfer]; exact ⟨fst,bd⟩
    simpa only [ArrayKernel.arithmetic,List.map_cons,Layered.block,result,List.length_cons,Nat.add_comm 1] using
      first.seq (ih _ ok.2 wide.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
