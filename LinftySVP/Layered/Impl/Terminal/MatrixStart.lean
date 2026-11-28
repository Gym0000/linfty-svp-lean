import LinftySVP.Layered.Impl.Terminal.MatrixSweep
import LinftySVP.Layered.Impl.Terminal.MatrixModel

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Model Kit Prime.Prepare

def initOps : Ops := [.mul 146 6 6,.add 61 60 146,.add 62 61 146,Machine.mov 144 60,Machine.mov 145 61,
  .add 143 0 Machine.two,.const 140 0,Machine.mov 147 6,.const 3 1,.const 5 0]
def header : Ops := Machine.loadSlot 60 Machine.Slot.matrices ++ Machine.loadSlot 6 Machine.Slot.dim ++ initOps
def initRegs : Finset ℕ := {3,5,61,62,140,143,144,145,146,147}
def headRegs : Finset ℕ := insert 245 (insert 60 (insert 6 initRegs))

def staged {w : Window} {n M : ℕ} (src : w.ptr+2+2*(n*n) ≤ M) (room : M+3*(n*n) ≤ w.hi) : Tape w n where
  src := w.ptr+2
  a := M
  f := M+n*n
  low := by have := w.above; omega
  apartSrc := src
  apartAF := le_rfl
  top := by omega

structure Header (w : Window) (M n : ℕ) (m : Memory) : Prop where
  origin : m 60=M
  front : m 61=((M+n*n : ℕ) : ℤ)
  back : m 62=((M+n*n+n*n : ℕ) : ℤ)
  dim : m 6=n
  one : m 3=1
  zero : m 5=0
  row : m 140=0
  count : m 147=n
  src : m 143=((w.ptr+2 : ℕ) : ℤ)
  ptrA : m 144=M
  ptrF : m 145=((M+n*n : ℕ) : ℤ)

private theorem initialize_path {w : Window} {m : Memory} {M n : ℕ}
    (base : m 0=w.ptr) (a : m 60=M) (dim : m 6=n) (zero : m 240=0) (two : m 242=2)
    (ptr : w.ptr ≤ M) (room : M+3*(n*n) ≤ w.hi) :
    let u := evalBlock initOps m
    Steps w (block initOps) m u 10 ∧ SameOutside initRegs m u ∧ Header w M n u := by
  let tr : List Merge.Words.Instruction := [.mul 146 6 6 n n,.add 61 60 146 M (n*n),.add 62 61 146 (M+n*n) (n*n),
    .add 144 60 240 M 0,.add 145 61 240 (M+n*n) 0,.add 143 0 242 w.ptr 2,.lit 140 0,.add 147 6 240 n 0,.lit 3 1,.lit 5 0]
  have high := w.above
  have nle : n ≤ n*n := by cases n with | zero => decide | succ n => exact Nat.le_mul_of_pos_right _ (by omega)
  have ok : Merge.Words.valid w initRegs tr m := by
    simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,initRegs,base,a,dim,two,zero]; omega
  obtain ⟨safe,wrote,eqn⟩ := Merge.Words.trace (by change 256 < _; omega) ok
  change safeBlock w initOps m at safe
  change writesIn initRegs initOps m at wrote
  change evalBlock initOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame wrote,?_⟩
  rw [eqn]
  constructor <;> simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply,a,dim]

theorem header_path {a : Input} {w : Window} {M s : ℕ} {m : Memory} (j : Fin a.n) (k : Option (Fin a.n))
    (raw : Packet.Stored m (w.ptr+2) (pairs (entries a.B))) (base : m 0=w.ptr) (rest : Bootstrap.Restored s m)
    (mat : m (s+36)=M) (dim : m (s+37)=a.n) (select : m 180=selector k) (pivot : m 181=j.val)
    (den : m 182=denominator a.B) (lo : 257 < s) (slots : s+37 < w.hi)
    (sep : w.ptr+2+2*(a.n*a.n) ≤ M) (room : M+3*(a.n*a.n) ≤ w.hi) (wide : stdWidth a ≤ w.width) :
    let u := evalBlock header m
    Steps w (block header) m u 16 ∧ SameOutside headRegs m u ∧ Header w M a.n u ∧
      State (staged sep room) (modelWords a j k wide) 0 u := by
  have nle := Nat.le_mul_of_pos_right a.n a.valid.1
  obtain ⟨load,f,mm⟩ := DirectoryBank.load 60 rest.spill mat lo (by omega) (Merge.Rank.address_word w (by omega : M ≤ w.hi))
  obtain ⟨get,g,nn⟩ := DirectoryBank.load 6 ((f 244 (by decide)).trans rest.spill) ((f _ (by simp; omega)).trans dim)
    lo slots (Merge.Rank.address_word w (by omega : a.n ≤ w.hi))
  have fg := f.union_trans g
  have base' := (fg 0 (by decide)).trans base
  have mM := (g 60 (by decide)).trans mm
  obtain ⟨ini,h,head⟩ := initialize_path base' mM nn ((fg 240 (by decide)).trans rest.zero)
    ((fg 242 (by decide)).trans rest.two) (by omega) room
  have all := (fg.union_trans h).mono (by decide : _ ⊆ headRegs)
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ load get) ini
  rw [show evalBlock header m = _ from (Merge.Signed.eval_append _ _ _).trans (congrArg (evalBlock initOps) (Merge.Signed.eval_append _ _ _))]
  refine ⟨run,all,head,head.dim,(all 180 (by decide)).trans select,(all 181 (by decide)).trans pivot,
    (all 182 (by decide)).trans den,(all 241 (by decide)).trans rest.one,(all 242 (by decide)).trans rest.two,
    ?_,?_,?_,?_,by intros; omega⟩
  · simpa [staged] using head.src
  · simpa [staged] using head.ptrA
  · simpa [staged] using head.ptrF
  · intro t ht
    have high := w.above
    obtain ⟨num,den⟩ := raw_at a raw t ht
    exact ⟨(all _ (by simp [staged,headRegs,initRegs]; omega)).trans num,
      (all _ (by simp [staged,headRegs,initRegs]; omega)).trans den⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
