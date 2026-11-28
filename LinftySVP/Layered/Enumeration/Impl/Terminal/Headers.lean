import LinftySVP.Layered.Enumeration.Impl.Terminal.Transfer

namespace LinftySVP.Layered.Enumeration.Impl.Terminal

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge
open Main.Impl.Terminal.Packet (Stored)

/-- Locate the descriptor from the immutable parent packet and initialize the transfer stride. -/
theorem locate_path {e : Window} {m : Memory} {parent len : ℕ}
    (lo : 257 < parent) (hi : parent+len+7 ≤ e.hi)
    (base : m 0 = (parent : ℤ)) (head : m parent = ((len+6 : ℕ) : ℤ)) :
    let u := evalBlock (locateHandle ++ [.const 229 1]) m
    Steps e (block (locateHandle ++ [.const 229 1])) m u 5 ∧
      SameOutside ({229,230,231} : Finset ℕ) m u ∧
      u 231 = ((parent+len+1 : ℕ) : ℤ) ∧ u 229 = 1 := by
  let ls : List Words.Instruction := [.load 231 0 parent (len+6), .add 231 0 231 parent (len+6),
    .lit 230 5, .sub 231 231 230 (parent+(len+6)) 5, .lit 229 1]
  have ok : Words.valid e ({229,230,231} : Finset ℕ) ls m := by
    simp [ls,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,base,head]; omega
  obtain ⟨sf,wr,eqn⟩ := Words.trace (by change 256 < e.hi; omega) ok
  change safeBlock e (locateHandle ++ [.const 229 1]) m at sf
  change writesIn _ (locateHandle ++ [.const 229 1]) m at wr
  change evalBlock (locateHandle ++ [.const 229 1]) m = _ at eqn
  refine ⟨Steps.block _ sf,evalBlock_frame wr,?_,?_⟩ <;> rw [eqn] <;>
    simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply] <;> omega

theorem save_handle_path {p : Prices} {a : Input} {parent len : ℕ} {m : Memory}
    (lo : 257 < parent) (hi : parent+len+7 ≤ (p.window a).hi)
    (base : m 0 = (parent : ℤ)) (head : m parent = ((len+6 : ℕ) : ℤ))
    (data : Stored m (parent+len+1) (p.handle a)) :
    ∃ u, Steps (p.window a) saveHandle m u 17 ∧
      SameOutside (Finset.Ico 229 238) m u ∧ Stored u 232 (p.handle a) := by
  obtain ⟨beg,f,ptr,stride⟩ := locate_path (e := p.window a) lo hi base head
  have words : Stored _ (parent+len+1) (p.handle a) := fun i h =>
    (f _ (by simp; omega)).trans (data i h)
  obtain ⟨u,read,rf,out⟩ := read_handle_path (by omega : 257 < parent+len+1) (by omega)
    ptr stride words
  refine ⟨u,beg.seq read,(f.union_trans rf).mono ?_,out⟩
  intro i hi
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢
  omega

theorem append_header_path {e : Window} (r : Fin 256) {m : Memory} {ptr len : ℕ}
    (lowReg : r.val ≤ 7) (lo : 257 < ptr) (hi : ptr+len+7 ≤ e.hi)
    (base : m r.val = (ptr : ℤ)) (br : m 1 = 257) (head : m ptr = (len : ℤ))
    (endPtr : m 257 = ((ptr+len+1 : ℕ) : ℤ)) :
    let u := evalBlock (appendHeader r) m
    Steps e (block (appendHeader r)) m u 8 ∧
      SameOutside ({228,229,230,231,ptr,257} : Finset ℕ) m u ∧
      u 229 = 1 ∧ u 231 = ((ptr+len+1 : ℕ) : ℤ) ∧
      u ptr = ((len+6 : ℕ) : ℤ) ∧ u 257 = ((ptr+len+1+6 : ℕ) : ℤ) := by
  let ls : List Words.Instruction := [.lit 229 1,.lit 230 6,.load 231 1 257 (ptr+len+1),
    .load 228 r ptr len,.add 228 228 230 len 6,.store r 228 ptr (len+6),
    .add 228 231 230 (ptr+len+1) 6,.store 1 228 257 (ptr+len+1+6)]
  have r1 : r.val ≠ 228 := by omega
  have r2 : r.val ≠ 229 := by omega
  have r3 : r.val ≠ 230 := by omega
  have r4 : r.val ≠ 231 := by omega
  have r5 : r.val ≠ 257 := by omega
  have p1 : ptr ≠ 228 := by omega
  have p2 : ptr ≠ 229 := by omega
  have p3 : ptr ≠ 230 := by omega
  have p4 : ptr ≠ 231 := by omega
  have p5 : ptr ≠ 257 := by omega
  have ok : Words.valid e ({228,229,230,231,ptr,257} : Finset ℕ) ls m := by
    simp [ls,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,r1,r2,r3,r4,r5,p1,p2,p3,p4,p5,base,br,head,endPtr] <;> omega
  obtain ⟨sf,wr,eqn⟩ := Words.trace (by change 256 < e.hi; omega) ok
  change safeBlock e (appendHeader r) m at sf; change writesIn _ (appendHeader r) m at wr
  change evalBlock (appendHeader r) m = _ at eqn
  refine ⟨Steps.block _ sf,evalBlock_frame wr,?_⟩
  rw [eqn]
  simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply] <;> omega

def appendWrites (ptr len : ℕ) : Finset ℕ :=
  {228,229,230,231,ptr,257} ∪ Finset.Ico (ptr+len+1) (ptr+len+7)

theorem append_handle_path {p : Prices} {a : Input} (r : Fin 256) {ptr : ℕ} {xs : List ℤ} {m : Memory}
    (lowReg : r.val ≤ 7) (lo : 257 < ptr) (hi : ptr+xs.length+7 ≤ (p.window a).hi)
    (base : m r.val = (ptr : ℤ)) (br : m 1 = 257) (head : m ptr = (xs.length : ℤ))
    (endPtr : m 257 = ((ptr+xs.length+1 : ℕ) : ℤ))
    (old : Stored m (ptr+1) xs) (saved : Stored m 232 (p.handle a)) :
    ∃ u, Steps (p.window a) (appendHandle r) m u 20 ∧ SameOutside (appendWrites ptr xs.length) m u ∧
      u ptr = ((xs.length+6 : ℕ) : ℤ) ∧ u 257 = ((ptr+xs.length+7 : ℕ) : ℤ) ∧
      Stored u (ptr+1) (xs ++ p.handle a) := by
  obtain ⟨beg,f,one,start,newHead,newEnd⟩ := append_header_path r lowReg lo hi base br head endPtr
  have bank : Stored (evalBlock (appendHeader r) m) 232 (p.handle a) := by
    intro i h
    have len : i < 6 := h
    exact (f _ (by simp; omega)).trans (saved i h)
  obtain ⟨u,write,wf,tail⟩ := write_handle_path (by omega : 257 < ptr+xs.length+1) (by omega) start one bank
  have frame := f.union_trans wf
  have small : SameOutside (appendWrites ptr xs.length) m u := frame.mono (by
    intro i h
    simp only [appendWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h ⊢
    omega)
  refine ⟨u,beg.seq write,small,(wf _ (by simp [Finset.mem_Ico]; omega)).trans newHead,
    (wf _ (by simp [Finset.mem_Ico]; omega)).trans (by simpa only [Nat.add_assoc] using newEnd),?_⟩
  intro i h
  by_cases hpre : i < xs.length
  · rw [List.getElem_append_left hpre]
    exact (small _ (by simp [appendWrites,Finset.mem_Ico]; omega)).trans (old i hpre)
  · have k : i-xs.length < (p.handle a).length := by simp only [List.length_append] at h; omega
    rw [List.getElem_append_right (by omega)]
    convert tail (i-xs.length) k using 2 <;> omega

end LinftySVP.Layered.Enumeration.Impl.Terminal
