import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Remaining
import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Call
import LinftySVP.Layered.Impl.Terminal.PricedPending

/-! # The `.reportBudget` search site with an abstract legacy guard call

Legacy `Budget.priced_call` with the concrete guard replaced by the frozen
`Main.Image.CallAt` contract, transported to the global pricing window. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination

theorem enlarge {w v : Window} (hi : w.hi ≤ v.hi) (words : w.width ≤ v.width)
    {t m u k} (path : Steps w t m u k) : Steps v t m u k := by
  intro s hs
  obtain ⟨z,zm,pc,live,run⟩ := path s hs
  refine ⟨z,zm,pc,live,?_⟩
  intro prog alive placed L enough
  have span := run prog alive placed L enough
  have addr : addressBits (max w.hi L) ≤ addressBits (max v.hi L) :=
    Nat.size_le_size (max_le_max_right L hi)
  have width : (w.env L).width ≤ (v.env L).width := by simp only [Window.env]; omega
  have unit : w.unit L ≤ v.unit L := by unfold Window.unit price; gcongr
  exact ⟨span.run,span.prefix.mono hi width,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k unit) _)⟩

/-- Model of one legacy guard call through its frozen call contract. -/
def guardModel (a : Input) (left fee : ℕ) : Comp (List ℤ) :=
  (costed enterOps ()).bind fun _ =>
    (mapC (answerWords fun k : ℕ => [(k : ℤ)]) (costed 24 (guardWork left fee))).bind
      fun y => costed leaveOps y

def guardReply (left fee : ℕ) : List ℤ :=
  answerWords (fun k : ℕ => [(k : ℤ)]) (guardWork left fee)

theorem guardModel_eq (a : Input) (left fee : ℕ) :
    guardModel a left fee = costed (enterOps+24+leaveOps) (guardReply left fee) := by
  simp [guardModel, guardReply, costed, mapC, Nat.add_assoc]

theorem guardReply_words (left fee : ℕ) :
    (guardReply left fee)[0]? = some (Budget.status left fee) ∧
      (fee ≤ left → (guardReply left fee)[1]? = some ((left-fee : ℕ) : ℤ)) := by
  by_cases h : fee ≤ left
  · simp [guardReply, guardWork_def, h, answerWords, Budget.status]
  · simp [guardReply, guardWork_def, h, answerWords, Budget.status]; rfl

theorem guardReply_ne (left fee : ℕ) : guardReply left fee ≠ [] := by
  by_cases h : fee ≤ left <;> simp [guardReply, guardWork_def, h, answerWords]

/-- Entry facts of the legacy guard site. -/
def BudgetPre (w : Window) (R : HProp) {a : Input} (p : Main.Request a .terminal)
    (dst len left fee : ℕ) (m : Memory) : Prop :=
  Owns w R m ∧ Wallet a w p dst len left m ∧ m 7 = (childWindow p w (Site.spill p)).ptr ∧
    m 9 = (left : ℤ) ∧ m 10 = (fee : ℤ)

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
