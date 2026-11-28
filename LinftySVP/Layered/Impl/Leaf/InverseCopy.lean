import LinftySVP.Layered.Impl.Leaf.InverseSource
import LinftySVP.Layered.Impl.Leaf.SignedDet

/-! Fill the two initial integer matrices from the already scanned leaf
basis, in two disjoint intervals below the leafLimit back link. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InverseCopy

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open Prime.Prepare.Bird (Layout Data MatrixData offset_lt)
open private Cursor Cursor.mk copyBody copy_loop copyRegs targetCells from LinftySVP.Layered.Impl.Prime.MatrixCopy

def table {n : ℕ} (A : RationalBasis n) : Array ℤ :=
  ((entries A).map (scaled (denominator A))).toArray

theorem table_length {n : ℕ} (A : RationalBasis n) : (table A).size = n*n := by
  simp [table,entries_length]

private theorem table_entries {n : ℕ} (A : RationalBasis n) :
    (entries A).map (scaled (denominator A)) =
      List.ofFn (fun k : Fin (n*n) => integers A k.divNat k.modNat) := by
  rw [List.ofFn_mul']
  simp only [entries,List.map_flatten,List.map_ofFn,Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change scaled (denominator A) (A i j) = integers A (Fin.mkDivMod i j).divNat (Fin.mkDivMod i j).modNat
  rw [Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]
  rfl

theorem matrix {n : ℕ} (A : RationalBasis n) : Matrix.ofArray (table A) (table_length A) = integers A := by
  have eq : table A = Array.ofFn (fun k : Fin (n*n) => integers A k.divNat k.modNat) := by
    simp [table,table_entries]
  have aux (arr : Array ℤ) (len : arr.size = n*n)
      (h : arr = Array.ofFn (fun k : Fin (n*n) => integers A k.divNat k.modNat)) :
      Matrix.ofArray arr len = integers A := by
    subst arr
    exact Matrix.ofArray_ofFn _
  exact aux (table A) (table_length A) eq

private def setup : Ops :=
  [.const 3 1,.const 5 0,.add 6 27 5,.mul 64 6 6,
   .const 67 6,.add 60 25 67,.add 61 60 64,.add 62 61 64,
   .add 65 110 5,.add 69 64 5,.add 70 60 5,.add 71 61 5]

def code : Text := .seq (block setup) (.whilePos 69 (block copyBody))
def bankWrites : Finset ℕ := {3,5,6,60,61,62,64,65,67,69,70,71}
def writes (p n : ℕ) := bankWrites ∪ targetCells (p+6) (p+6+n*n) (n*n)

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "inverse_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    setup,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,Op.instruction,Op.eval,
    Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,List.mem_cons,List.not_mem_nil,
    or_false,or_imp,forall_and,forall_eq,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,
    Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private structure Headers (m : Memory) (n src p : ℕ) : Prop where
  first : m 60 = (p+6 : ℕ)
  second : m 61 = (p+6+n*n : ℕ)
  third : m 62 = (p+6+n*n+n*n : ℕ)
  dim : m 6 = n
  zero : m 5 = 0

private theorem setup_path {w : Window} {m : Memory} {n p src D : ℕ}
    (nReg : m 27 = n) (srcReg : m 110 = src) (spillReg : m 25 = p) (den : m 66 = D)
    (lo : 257 < src) (between : src+2*(n*n) ≤ p+6) (hi : p+6+3*(n*n) ≤ w.hi) :
    let u := evalBlock setup m
    Steps w (block setup) m u 12 ∧ SameOutside bankWrites m u ∧
      Cursor D src (p+6) (p+6+n*n) (n*n) u ∧ Headers u n src p := by
  have cut := Nat.le_mul_self n
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w6 : bits (6 : ℤ) ≤ (w.env 0).width := address_word (by omega : 6 ≤ w.hi)
  have wn := address_word (w := w) (addr := n) (by omega)
  have ws := address_word (w := w) (addr := src) (by omega)
  have wp := address_word (w := w) (addr := p) (by omega)
  have wN := address_word (w := w) (addr := n*n) (by omega)
  have wA := address_word (w := w) (addr := p+6) (by omega)
  have wF := address_word (w := w) (addr := p+6+n*n) (by omega)
  have sq : (n : ℤ)*n = (n*n : ℕ) := by push_cast; rfl
  refine ⟨Steps.block _ (by inverse_eval),evalBlock_frame (by unfold bankWrites; inverse_eval),?_,?_⟩
  · apply Cursor.mk <;> inverse_eval
  · constructor <;> inverse_eval

def layout {w : Window} {n src p : ℕ}
    (lo : 257 < src) (before : src+2*(n*n) ≤ p+6) (room : p+6+3*(n*n) ≤ w.hi) :
    Layout w n :=
  ⟨p+6,p+6+n*n,p+6+n*n+n*n,by omega,by omega,by omega,by omega,by omega,
    by omega,range_disjoint (by omega),range_disjoint (by omega),range_disjoint (by omega)⟩

private theorem table_read {n p : ℕ} {A : RationalBasis n} {m : Memory}
    (words : readWordsAt m p ((entries A).map (scaled (denominator A)))) :
    MatrixData n p (BirdDet.get n (table A)) m := by
  intro i hi j hj
  have idx := offset_lt hi hj
  have len : ((entries A).map (scaled (denominator A))).length = n*n := by simp [entries_length]
  change _ = (table A).getD (n*i+j) 0
  have lo : i*n+j < (entries A).length := by rw [entries_length]; exact idx
  simpa [table,Array.getD,Nat.mul_comm n i,lo] using words (i*n+j) (by omega)

/-- Two contiguous integer copies and a third free scratch slice. The
original canonical leaf basis and its denominator are physical inputs. -/
theorem path {w : Window} {n src p : ℕ} {A : RationalBasis n} {m : Memory}
    (nReg : m 27 = n) (srcReg : m 110 = src) (spill : m 25 = p) (den : m 66 = denominator A)
    (source : readWordsAt m src (pairs (entries A)))
    (lo : 257 < src) (before : src+2*(n*n) ≤ p+6) (room : p+6+3*(n*n) ≤ w.hi)
    (word : bits (denominator A : ℤ) ≤ (w.env 0).width)
    (width : ∀ q ∈ entries A, bits q.num ≤ (w.env 0).width ∧ bits (q.den : ℤ) ≤ (w.env 0).width ∧
      bits (scaled (denominator A) q) ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (15+14*(n*n)) ∧ SameOutside (writes p n) m u ∧
      Data (layout lo before room) (BirdDet.get n (table A)) (BirdDet.get n (table A)) u := by
  obtain ⟨head,sf,cursor,regs⟩ := setup_path nReg srcReg spill den lo before room
  let v := evalBlock setup m
  have len : (entries A).length = n*n := entries_length A
  obtain ⟨u,body,keep,first,second⟩ := copy_loop (denominator A) src (p+6) (p+6+n*n) (entries A) v
    (by rw [len]; exact cursor) lo (by rw [len]; exact before)
    (by rw [len]) (by rw [len]; omega) (source.keep sf lo (by decide)) word width
  rw [len] at keep body
  have keepReg (i : ℕ) (hi : i < 258) (safe : i ∉ copyRegs) : u i = v i := by
    apply keep
    simp only [targetCells,cellRange,Finset.mem_union,Finset.mem_Ico,not_or]
    exact ⟨safe,by omega,by omega⟩
  refine ⟨u,?_,(sf.mono Finset.subset_union_left).trans (keep.mono Finset.subset_union_right),?_⟩
  · rw [show 15+14*(n*n) = 12+(14*(n*n)+3) by omega]
    exact head.seq body
  · have x : v 3 = 1 := by simp [v,setup,evalBlock,Named.Op.lower,bankAddr,Op.eval,
      Finsupp.update_apply,Fin.coe_ofNat_eq_mod]
    exact ⟨(keepReg 60 (by decide) (by decide)).trans regs.first,
      (keepReg 61 (by decide) (by decide)).trans regs.second,
      (keepReg 62 (by decide) (by decide)).trans regs.third,
      (keepReg 6 (by decide) (by decide)).trans regs.dim,
      (keepReg 3 (by decide) (by decide)).trans x,
      (keepReg 5 (by decide) (by decide)).trans regs.zero,
      table_read first,table_read second⟩

end LinftySVP.Layered.Main.Impl.Leaf.InverseCopy
