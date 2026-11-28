import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueLinear
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitScalarsV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

macro "glue_read_fields" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; simp (config := {failIfUnchanged := false}) <;> omega)
    | (intro i; simp (config := {failIfUnchanged := false}) <;> omega)))

theorem glueMove (w : Window) (fp dst src x : ℕ) (hf : 257<fp) (a : fp+src<w.hi)
    (b : fp+dst<w.hi) (word : addressBits x ≤ (w.env 0).width) :
    Top.PRule w (code (SlideWorkspace.move dst src)) {152,155,fp+dst}
      [reg 14 fp,field fp src x] [field fp dst x] 6 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (move_parent fp dst src x hf) rfl)
  intro u h
  obtain ⟨v,i,first,_,fr,mid⟩ := read_parent_in w fp src x 152 hf a word u h
  have base : (reg 14 fp).Holds v := by
    apply (scalar_holds ..).mpr
    exact (fr _ (by decide)).trans ((scalar_holds ..).mp h.1)
  obtain ⟨z,j,second,_,_,_⟩ := write_parent_in w fp dst x 152 (by decide) hf b word v ⟨base,mid.1,trivial⟩
  exact ⟨z,_,first.seq second⟩

theorem gluePeek (w : Window) (p i z : ℕ) (r : R) (hp : 257<p) (hr : ConditionBank.slot r=r)
    (bound : p+i<w.hi) (word : addressBits z ≤ (w.env 0).width) :
    Top.PRule w (code (ConditionProgram.peek i r)) {155,r.val}
      [reg 151 p,field p i z] [reg r.val z] 3 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (peek_uniform p i z r hp hr) rfl)
  intro u h
  change ∃ _ _, Steps w (block [.const 155 i,.add 155 151 155,.load (ConditionBank.slot r) 155]) u _ _
  rw [hr]
  have loc : ((p:ℤ)+i).toNat=p+i := by omega
  refine ⟨_,_,Steps.block _ ?_⟩
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
    Op.eval,Finsupp.update_apply,((scalar_holds ..).mp h.1),((scalar_holds ..).mp h.2.1),loc,show p+i≠155 by omega]
  window_close

/-- A parent-slot binary operation runs directly after the two priced loads. -/
theorem glueFieldArithmetic (w : Window) (mul : Bool) (fp dst a b x y : ℕ) (hf : 257<fp)
    (da : fp+dst<w.hi) (aa : fp+a<w.hi) (ba : fp+b<w.hi)
    (vx : x<w.hi) (vy : y<w.hi) (result : (if mul then x*y else x+y)<w.hi) :
    Top.PRule w (code (if mul then SlideWorkspace.mulSlot dst a b else SlideWorkspace.addSlot dst a b))
      {152,153,155,fp+dst} [reg 14 fp,field fp a x,field fp b y]
      [field fp dst (if mul then x*y else x+y)] 10 := by
  let reads (k : ℕ) (r : R) : Ops := [.const 155 k,.add 155 14 155,.load r 155]
  let stores : Ops := [.const 155 dst,.add 155 14 155,.store 155 152]
  have loc (n : ℕ) : ((fp:ℤ)+n).toNat=fp+n := by omega
  have neq (n r : ℕ) (nr : r≤255) : (fp+n=r)=False := eq_false (by omega)
  cases mul
  all_goals simp only [Bool.false_eq_true,↓reduceIte] at result ⊢
  all_goals apply ShortPage.recoverPaid (SlideStraightCost.paid (by first | exact add_parent fp dst a b x y hf | exact multiply_parent fp dst a b x y hf) rfl)
  all_goals
    intro u h
    have right : u (fp+b)=(y:ℤ) := (scalar_holds ..).mp h.2.2.1
    first | apply glueLinear (os := reads a 152 ++ reads b 153 ++ [.add 152 152 153] ++ stores) rfl
          | apply glueLinear (os := reads a 152 ++ reads b 153 ++ [.mul 152 152 153] ++ stores) rfl
    simp (disch := decide) [reads,stores,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
      memoryAddresses,operands,Op.eval,Finsupp.update_apply,((scalar_holds ..).mp h.1),((scalar_holds ..).mp h.2.1),right,loc,neq]
    window_close

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
