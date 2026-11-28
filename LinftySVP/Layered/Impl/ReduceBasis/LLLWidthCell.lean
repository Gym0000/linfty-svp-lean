import LinftySVP.Layered.Impl.ReduceBasis.LLLBitLength
import LinftySVP.Layered.Impl.ReduceBasis.ArrayLifting
import LinftySVP.Preprocessing.Encoding

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel Preprocessing FasterSVP.GDD26

def sumLengths : List Arith := [.add 41 41 42,.add 41 41 41,.lit 42 3,.add 41 41 42,.add 50 50 41]
def chargeCell (e : Entry) : Text := .seq (readField e false 41) (.seq (LLLBits.code 41 41)
  (.seq (readField e true 42) (.seq (LLLBits.code 42 42) (ArrayKernel.arithmetic sumLengths))))

def EntrySafe (e : Entry) := e.base.val<41 ∧ e.stride.val<41 ∧ e.row.val<41 ∧ e.col.val<41

theorem cellUpdate {K l h e key} (a : @AtCell K l h e key) (p : Port) (z : ℤ)
    (eb : e.base≠p) (es : e.stride≠p) (er : e.row≠p) (ec : e.col≠p) :
    AtCell l (Function.update h p (some z)) e key := by
  rcases a with ⟨a,b,c,d,f⟩; constructor <;> simp_all [Function.update_apply]

theorem chargeCellPath {K} {l : Layout K} {h : Headers} {a : Grid K} {e k}
    (src : AtCell l h e k) (safe : EntrySafe e) (q : ℚ) (hq : a k=some q)
    (x : ℤ) (acc : h 50=some x) (empty : h 41=none ∧ h 42=none) :
    Nonempty (Path (chargeCell e) (l.store h a) (l.store (Function.update h 50 (some (x+(encRat q).length))) a)) := by
  let h₁ := Function.update h (41 : Port) (some q.num)
  let h₂ := Function.update h₁ (41 : Port) (some (bits q.num : ℤ))
  let h₃ := Function.update h₂ (42 : Port) (some (q.den : ℤ))
  let h₄ := Function.update h₃ (42 : Port) (some (bits (q.den : ℤ) : ℤ))
  let first := readFieldPath (a := a) src false 41 q hq
  obtain ⟨nx⟩ := LLLBits.path l h₁ a 41 41 q.num (by simp [h₁])
  obtain ⟨a₁,a₂,a₃,a₄⟩ := safe
  have lo (p : Port) (hl : p.val<41) : p≠41 := fun ep => by subst p; change 41<41 at hl; omega
  have src₂ := cellUpdate (cellUpdate src 41 q.num (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄))
    41 (bits q.num : ℤ) (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄)
  let second := readFieldPath (a := a) src₂ true 42 q hq
  obtain ⟨dx⟩ := LLLBits.path l h₃ a 42 42 (q.den : ℤ) (by simp [h₃])
  have ok : defined sumLengths h₄ := by
    simp [sumLengths,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,acc,Function.update_apply]
  obtain ⟨add⟩ := arithPath l a sumLengths h₄ ok
  refine ⟨(first.seq (nx.seq (second.seq (dx.seq add)))).weaken ?_⟩
  apply headers_inc
  have n : bits q.num=q.num.natAbs.size := rfl
  have d : bits (q.den : ℤ)=q.den.size := rfl
  intro i z hit
  by_cases p : i=50 <;> by_cases b : i=41 <;> by_cases c : i=42 <;>
    simp_all [sumLengths,result,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,Function.update_apply,
      Encoding.encRat_length,Nat.cast_add,Nat.cast_mul,n,d] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
