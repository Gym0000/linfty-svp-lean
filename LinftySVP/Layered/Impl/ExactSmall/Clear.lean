import LinftySVP.Layered.Impl.ExactSmall.ClearPasses
import LinftySVP.Layered.Impl.ExactSmall.Bounds

/-! Transform a canonical rational matrix packet into the integral
read-only table placed immediately after its break. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Clear
open Algorithm Structured Kit Model C5 FasterSVP.GDD26
open ReduceBasis (addressWidth)

def start : Ops := [.const 66 1,.const 74 0,.add 87 0 66,.load 69 87,.add 87 87 66,
  .load 76 1,.mul 88 69 69,.const 85 1]
def reset : Ops := [.add 87 0 66,.add 87 87 66,.add 90 76 74,.mul 88 69 69]
def code : Text := .seq (block start) (.seq denominators (.seq (block reset) entries))
def tablePtr (w : Window) (n : ℕ) := w.ptr+2+2*(n*n)

theorem matrixWords {n} (A : Mat n n) : wordsB A = (n : ℤ) :: (rationals A).flatMap wordsQ := by
  simp [wordsB,wordsV,rationals,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_ofFn,
    Function.comp_def]

theorem size_rationals {n} (A : Mat n n) : (rationals A).length = n*n := by
  simp [rationals,List.length_flatten,List.map_ofFn,Function.comp_def]

theorem size_words {n} (A : Mat n n) : (wordsB A).length = 1+2*(n*n) := by
  rw [matrixWords]
  simp [List.length_flatMap,wordsQ,size_rationals,Nat.mul_comm,Nat.add_comm]

theorem data_integral {n} (A : Mat n n) :
    (rationals A).map (integer (common (rationals A))) = rowWords (List.ofFn (integral A)) := by
  simp [rationals,rowWords,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def]
  rfl

structure Ready (w : Window) {n} (A : Mat n n) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  one : m 66 = 1
  dim : m 69 = n
  zero : m 74 = 0
  matrix : m 76 = tablePtr w n
  den : m 85 = common (rationals A)
  data : Cells m (tablePtr w n) (rowWords (List.ofFn (integral A)))

private theorem start_run {w : Window} {m : Memory} {n} (A : Mat n n) (h : PacketData w (wordsB A) m) :
    let v := evalBlock start m
    let o := tablePtr w n
    Steps w (block start) m v 8 ∧ SameOutside {66,69,74,76,85,87,88} m v ∧
      v 66 = 1 ∧ v 69 = (n : ℤ) ∧ v 74 = 0 ∧ v 76 = (o : ℤ) ∧ v 85 = 1 ∧
      v 87 = (w.ptr+2 : ℕ) ∧ v 88 = (n*n : ℕ) := by
  have above := w.above
  have room := h.room
  rw [size_words] at room
  have put : w.ptr+(wordsB A).length+1 = tablePtr w n := by rw [size_words]; unfold tablePtr; omega
  have base := h.base
  have br := h.brkReg
  have breakPos := h.brk.trans (congrArg Nat.cast put)
  have hd : m (w.ptr+1) = (n : ℤ) := h.word 0 (by simp [wordsB])
  have wp : addressBits w.ptr ≤ (w.env 0).width := addressWidth (by omega)
  have op : addressBits (tablePtr w n) ≤ (w.env 0).width := addressWidth (by omega)
  have sqn : n ≤ n*n := by simpa only [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) n
  have wn : addressBits n ≤ (w.env 0).width := addressWidth (show n ≤ w.hi by omega)
  have w257 : bits 257 ≤ (w.env 0).width := addressWidth (show 257 ≤ w.hi by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have next : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact addressWidth (by omega)
  have pe : ((w.ptr : ℤ)+1).toNat = w.ptr+1 := by omega
  have safe : safeBlock w start m := by
    simp (disch := omega) [start,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      ite_eq_right,memoryAddresses,operands,base,br,pe,hd,breakPos,show bits 0 = 0 from rfl]; omega
  have touch : writesIn {66,69,74,76,85,87,88} start m := by simp [start,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  simp (disch := omega) [start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    base,br,hd,pe,breakPos]
  ring

private theorem reset_run {w : Window} {m : Memory} {n o : ℕ} (base : m 0 = w.ptr) (one : m 66 = 1)
    (zero : m 74 = 0) (dest : m 76 = o) (dim : m 69 = n) (lo : w.ptr+2 ≤ o) (room : o ≤ w.hi)
    (dn : n ≤ w.hi) :
    let v := evalBlock reset m
    Steps w (block reset) m v 4 ∧ SameOutside {87,88,90} m v ∧ v 87 = (w.ptr+2 : ℕ) ∧
      v 88 = (n*n : ℕ) ∧ v 90 = (o : ℤ) := by
  have ab := w.above
  have wp : addressBits w.ptr ≤ (w.env 0).width := addressWidth (by omega)
  have wo : addressBits o ≤ (w.env 0).width := addressWidth room
  have wn : addressBits n ≤ (w.env 0).width := addressWidth dn
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have next : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact addressWidth (by omega)
  have safe : safeBlock w reset m := by
    simp [reset,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,base,one,zero,dim,dest,show bits 0 = 0 from rfl]; omega
  have touch : writesIn {87,88,90} reset m := by simp [reset,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  simp [reset,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,one,zero,dim,dest]
  ring

theorem run {w : Window} {m : Memory} {n} (A : Mat n n) (h : PacketData w (wordsB A) m)
    (room : tablePtr w n+n*n ≤ w.hi) (kw : (capacity A).size ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (prepareSteps n) ∧ SameOutside (footprint w) m u ∧ Ready w A u := by
  let xs := rationals A
  let o := tablePtr w n
  have len : xs.length = n*n := size_rationals A
  have above := w.above
  have loc : w.ptr+2+2*(n*n) = o := rfl
  have sqn : n ≤ n*n := by simpa only [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) n
  have orig : Pairs m (w.ptr+2) xs := by
    intro j hj
    have data : PacketData w ((n : ℤ)::xs.flatMap wordsQ) m := matrixWords A ▸ h
    have hr : m (w.ptr+1+(j+1)) = (xs.flatMap wordsQ)[j] := data.word (j+1) (by simpa using hj)
    rwa [show w.ptr+2+j = w.ptr+1+(j+1) by omega]
  obtain ⟨path,f0,one,dim,zero,dest,acc,ptr,left⟩ := start_run A h
  have dw : (common xs).size ≤ (w.env 0).width := (Nat.size_le_size (common_capacity A)).trans kw
  obtain ⟨v,denRun,f1,den⟩ := denominators_run (w := w) xs (w.ptr+2) 1 ptr acc (by simpa only [len] using left) one
    (fun j hj => (f0 _ (by simp; omega)).trans (orig j hj)) (by omega) (by omega) (by decide) (by simpa using dw)
  simp only [one_mul] at den
  have after (i : ℕ) (a : i ∉ denWrites) (b : i ∉ ({66,69,74,76,85,87,88} : Finset ℕ)) :
      v i = m i := (f1 i a).trans (f0 i b)
  have vo := (f1 66 (by decide)).trans one
  have vz := (f1 74 (by decide)).trans zero
  have vp := (f1 76 (by decide)).trans dest
  have vd := (f1 69 (by decide)).trans dim
  obtain ⟨resetPath,f2,ptr',left',dest'⟩ := reset_run ((after 0 (by decide) (by decide)).trans h.base)
    vo vz vp vd (by omega) (by omega) (by omega)
  have before (j : ℕ) (hj : 256 < j) : evalBlock reset v j = m j :=
    (f2 j (by simp; omega)).trans (after j (by simp [denWrites,show ctl = 256 from rfl]; omega) (by simp; omega))
  have bitsX (x : ℚ) (hx : x ∈ xs) : bits x.num ≤ (w.env 0).width ∧ x.den.size ≤ (w.env 0).width ∧
      bits (integer (common xs) x) ≤ (w.env 0).width := by
    obtain ⟨row,hrow,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have enc := Preprocessing.matrix_entry_encoding_length_le A i j
    change (encRat (A i j)).length ≤ size A at enc
    rw [Preprocessing.Encoding.encRat_length] at enc
    have ws := capacity_size A
    have ib : 2^(2*size A) ≤ capacity A := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨?_,by omega,(Nat.size_le_size ((coordinate_bound A i j).trans ib)).trans kw⟩
    change (A i j).num.natAbs.size ≤ _; omega
  obtain ⟨u,entryRun,f3,stored⟩ := entries_run (w := w) xs (w.ptr+2) o (common xs) ptr' dest'
    ((f2 85 (by decide)).trans den) (by simpa only [len] using left') ((f2 66 (by decide)).trans vo)
    (fun j hj => (before _ (by omega)).trans (orig j hj)) (by omega) (by omega) (by omega) dw bitsX
  rw [data_integral A] at stored
  have out (i : ℕ) (hreg : i ∉ regs) (hlo : i ≤ 256) := f3 i (by simp [writes,hreg]; omega)
  have back (i : ℕ) (a : i ∉ regs) (b : i ≤ 256) (c : i ∉ ({87,88,90} : Finset ℕ)) :=
    (out i a b).trans (f2 i c)
  have inclRegs : Finset.range 257 ⊆ footprint w := by intro j hj; apply Finset.mem_union_left; simp at hj ⊢; omega
  have incl : writes o xs.length ⊆ footprint w := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · apply inclRegs; simp [regs,show ctl = 256 from rfl] at hj; simp; omega
    · obtain ⟨low,high⟩ := Finset.mem_Ico.mp hj; apply Finset.mem_union_right; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  refine ⟨u,?_,(f0.mono ((show {66,69,74,76,85,87,88} ⊆ Finset.range 257 by decide).trans inclRegs)).trans
    ((f1.mono ((show denWrites ⊆ Finset.range 257 by decide).trans inclRegs)).trans
    ((f2.mono ((show {87,88,90} ⊆ Finset.range 257 by decide).trans inclRegs)).trans (f3.mono incl))),?_⟩
  · have seq := path.seq (denRun.seq (resetPath.seq entryRun))
    rw [len] at seq
    rw [show prepareSteps n = 8+(8*(n*n)+3+(4+(12*(n*n)+3))) by unfold prepareSteps; ring]
    exact seq
  · exact ⟨(back 0 (by decide) (by decide) (by decide)).trans ((after 0 (by decide) (by decide)).trans h.base),
      (back 1 (by decide) (by decide) (by decide)).trans ((after 1 (by decide) (by decide)).trans h.brkReg),
      (back 2 (by decide) (by decide) (by decide)).trans ((after 2 (by decide) (by decide)).trans h.top),
      (back 66 (by decide) (by decide) (by decide)).trans vo,(back 69 (by decide) (by decide) (by decide)).trans vd,
      (back 74 (by decide) (by decide) (by decide)).trans vz,(back 76 (by decide) (by decide) (by decide)).trans vp,
      (back 85 (by decide) (by decide) (by decide)).trans den,stored⟩

end LinftySVP.Layered.Main.Impl.ExactSmall.Clear
