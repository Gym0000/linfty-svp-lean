import LinftySVP.Layered.Impl.Terminal.DirectoryOpening
import LinftySVP.Layered.Impl.Terminal.Bird

/-! Actual integer and unit-column entries used in terminal determinant calls. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Model Kit Prime.Prepare
open private Machine.equal Machine.detEntry from LinftySVP.Layered.Impl.Terminal.Index

def ordinaryOps : Ops := [.load 148 143,.add 149 143 Machine.one,.load 149 149,.ediv 149 182 149,.mul 148 148 149]
def unitEntry : Text := .seq (.atom (.add 149 140 Machine.one)) (Machine.equal 149 180 (Machine.set 148 1) (Machine.set 148 0))
def selectEntry : Text := .ifPos 180 (Machine.equal 141 181 unitEntry (block ordinaryOps)) (block ordinaryOps)
def advanceOps : Ops := [.store 144 148,.store 145 148,.add 144 144 Machine.one,.add 145 145 Machine.one,
  .add 143 143 Machine.two,.add 141 141 Machine.one]
theorem entry_text : Machine.detEntry=.seq selectEntry (block advanceOps) := rfl

def value (D sel pivot row col : ℕ) (q : ℚ) : ℤ :=
  if sel=0 ∨ col ≠ pivot then scaled D q else if row+1=sel then 1 else 0

def selectRegs : Finset ℕ := {148,149,239,ctl}

theorem ordinary {w : Window} {m : Memory} (D p : ℕ) (q : ℚ)
    (bank : m 241=1) (ptr : m 143=p) (denom : m 182=D)
    (num : m p=q.num) (den : m (p+1)=(q.den : ℤ)) (lo : 257 < p) (room : p+1 < w.hi)
    (dw : bits (D : ℤ) ≤ (w.env 0).width) (nw : bits q.num ≤ (w.env 0).width)
    (qw : bits (q.den : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock ordinaryOps m
    Steps w (block ordinaryOps) m u 5 ∧ SameOutside selectRegs m u ∧ u 148=scaled D q := by
  let tr : List Merge.Signed.Line := [.load 148 143 p q.num,.add 149 143 241 p 1,
    .load 149 149 (p+1) q.den,.div 149 182 149 D q.den,.mul 148 148 149 q.num ((D : ℤ)/q.den)]
  have pw : addressBits p ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have divW := (cast_bits_le (Nat.div_le_self D q.den)).trans dw
  change addressBits D ≤ _ at dw
  change addressBits q.den ≤ _ at qw
  change addressBits (D/q.den) ≤ _ at divW
  have ok : Merge.Signed.valid w selectRegs tr m := by
    simp [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.put,Merge.Signed.Line.dest,
      Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,selectRegs,ptr,bank,denom,num,den,
      show p+1≠148 by omega,show p+1≠149 by omega,← Int.natCast_ediv] <;>
      (repeat' apply And.intro) <;> first | assumption | omega
  obtain ⟨safe,touch,res⟩ := Merge.Signed.trace (by omega : 256 < w.hi) ok
  change safeBlock w ordinaryOps m at safe
  change writesIn selectRegs ordinaryOps m at touch
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  change evalBlock ordinaryOps m = _ at res
  rw [res]
  simp [tr,scaled,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,Merge.Signed.Line.value,
    Layered.Refines.Arithmetic.eval,Finsupp.update_apply]

private def testOps (x y : Fin 256) : Ops := [.sub 239 x y,.mul 239 239 239]

private theorem test {w : Window} {m : Memory} (x y : Fin 256) {a b n : ℕ} (rx : m x.val=a) (ry : m y.val=b)
    (aFit : a ≤ n) (bFit : b ≤ n) (room : n*n ≤ w.hi) (high : 256 < w.hi) :
    let u := evalBlock (testOps x y) m
    Steps w (block (testOps x y)) m u 2 ∧ SameOutside {239} m u ∧
      (0 < u 239 ↔ a ≠ b) ∧ bits (u 239) ≤ (w.env 0).width := by
  let d := (a : ℤ)-b
  have nd : d.natAbs ≤ n := by dsimp [d]; omega
  have nn : n ≤ w.hi := by by_cases z : n=0 <;> first | omega | exact (Nat.le_mul_of_pos_right n (by omega)).trans room
  have aw : addressBits a ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have bw : addressBits b ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have dw : bits d ≤ (w.env 0).width := (Nat.size_le_size nd).trans (Merge.Rank.address_word w nn)
  have sw : bits (d*d) ≤ (w.env 0).width := by
    change (d*d).natAbs.size ≤ _
    rw [Int.natAbs_mul]; exact (Nat.size_le_size (Nat.mul_le_mul nd nd)).trans (Merge.Rank.address_word w room)
  have lx := x.isLt
  have ly := y.isLt
  change bits ((a : ℤ)-b) ≤ _ at dw
  have safe : safeBlock w (testOps x y) m := by
    simp [testOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,rx,ry,aw,bw,dw]; omega
  have touch : writesIn {239} (testOps x y) m := by simp [testOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have eqn : evalBlock (testOps x y) m 239=d*d := by simp [testOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rx,ry,d]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,eqn ▸ sw⟩
  rw [eqn,mul_self_pos]; dsimp [d]; omega

/-- Runs the selected arm after the equality test and includes the control
cell write on a true equality. Both arms return the same shape of postcondition. -/
theorem compare {w : Window} {m : Memory} {yes no : Text} (x y : Fin 256) {a b n K : ℕ}
    (rx : m x.val=a) (ry : m y.val=b) (aFit : a ≤ n) (bFit : b ≤ n) (room : n*n ≤ w.hi) (high : 256 < w.hi)
    (out : ℤ) (run : ∀ v, SameOutside {239} m v →
      ∃ u k, Steps w (if a=b then yes else no) v u k ∧ k ≤ K ∧ SameOutside selectRegs v u ∧ u 148=out) :
    ∃ u k, Steps w (Machine.equal x y yes no) m u k ∧ k ≤ K+5 ∧ SameOutside selectRegs m u ∧ u 148=out := by
  obtain ⟨head,keep,sign,width⟩ := test x y rx ry aFit bFit room high
  obtain ⟨u,k,body,paid,f,val⟩ := run _ keep
  have start := keep.mono (by decide : ({239}:Finset ℕ) ⊆ selectRegs)
  by_cases he : a=b
  · rw [ite_eq_left he] at body
    exact ⟨_,_,head.seq (Steps.ifFalse (r := (239 : Fin 256)) (fun pos => (sign.mp pos) he) high width body),
      by omega,(start.trans f).update (by decide) 1,by simpa [Finsupp.update_apply,show ctl=256 by rfl] using val⟩
  · rw [ite_eq_right he] at body
    exact ⟨u,_,head.seq (Steps.ifTrue (r := (239 : Fin 256)) (sign.mpr he) high width body),by omega,start.trans f,val⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
