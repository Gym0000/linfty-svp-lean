import LinftySVP.Layered.Impl.ReduceBasis.LLLWidths
import LinftySVP.Layered.Impl.ReduceBasis.ArrayConditional

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5

def billOps : List Arith :=
  [.lit 61 2,.add 61 60 61,.mul 61 61 61,.mul 61 61 61,.mul 61 61 61,
   .lit 62 64,.mul 61 62 61,.add 56 56 61]
def peakCode := testLess 57 60 (block (copyIndex 60 57)) .skip
def billCode : Text := .seq (ArrayKernel.arithmetic billOps) peakCode

theorem billPath {K} (l : Layout K) (h : Headers) (a : Grid K)
    (w old peak : ℕ) (width : h 60=some (w : ℤ)) (ops : h 56=some (old : ℤ)) (pk : h 57=some (peak : ℤ))
    (empty : h 61=none ∧ h 62=none) :
    let fee := arithmeticFee w
    let out := Function.update (Function.update h 56 (some ((old+fee : ℕ) : ℤ))) 57 (some ((max peak w : ℕ) : ℤ))
    Nonempty (Path billCode (l.store h a) (l.store out a)) := by
  intro fee out
  let h₁ := Function.update h (56 : Port) (some ((old+fee : ℕ) : ℤ))
  have ok : defined billOps h := by simp [billOps,defined,Arith.ready,Arith.val,Arith.dst,Arith.update,width,ops,Function.update_apply]
  obtain ⟨exec⟩ := arithPath l a billOps h ok
  have p : (fee : ℤ)=64*((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2)*
      ((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2)*((w : ℤ)+2) := by dsimp [fee,arithmeticFee]; push_cast; ring
  have add : Path (ArrayKernel.arithmetic billOps) (l.store h a) (l.store h₁ a) := by
    apply exec.weaken; apply headers_inc
    intro i z hz
    by_cases eq : i=56
    · subst i; simp [h₁] at hz
      simp [billOps,result,Arith.update,Arith.val,Arith.dst,width,ops,Function.update_apply,← hz,p]
      ring
    · by_cases f : i=61 <;> by_cases g : i=62 <;>
        simp_all [h₁,billOps,result,Arith.update,Arith.val,Arith.dst,Function.update_apply]
  suffices maxPath : Nonempty (Path peakCode (l.store h₁ a) (l.store out a)) from ⟨add.seq (Classical.choice maxPath)⟩
  have oldPeak : h₁ 57=some (peak : ℤ) := by simp [h₁,pk]
  have wval : h₁ 60=some (w : ℤ) := by simp [h₁,width]
  apply comparePath l h₁ a 57 60 _ _ oldPeak wval (l.publicStore _ _ ctl (by simp [temps]))
  · intro pos
    have le : peak≤w := by omega
    simpa [out,h₁,max_eq_right le] using copyIndexPath l h₁ a 60 57 (w : ℤ) wval
  · intro neg
    have le : w≤peak := by omega
    have eq : out=h₁ := by
      funext i; by_cases ei : i=57 <;> simp_all [out,h₁,max_eq_left le]
    rw [eq]; exact ⟨Path.skip _⟩

def active (p m d n ops peak original : ℕ) : Headers :=
  Function.update (Function.update (Function.update (Function.update (headers p m d) 30 (some (n : ℤ)))
    55 (some (original : ℤ))) 56 (some (ops : ℤ))) 57 (some (peak : ℤ))

theorem activeShape (p m d n ops peak original : ℕ) : Shape p m d (active p m d n ops peak original) :=
  ((((Shape.initial _ _ _).set 30 (by simp [ShapeSlot]) _).set 55 (by simp [ShapeSlot]) _).set 56
    (by simp [ShapeSlot]) _).set 57 (by simp [ShapeSlot]) _

def tagged (h : Headers) (tag : ℕ) := Function.update h (29 : Port) (some (tag : ℤ))

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
