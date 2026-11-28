import LinftySVP.Layered.Enumeration.Impl.Terminal.Code
import LinftySVP.Layered.Impl.Merge.Signed

/-! Bounded descriptor moves. Only addresses have destAddr fit below the execution ceiling. -/

namespace LinftySVP.Layered.Enumeration.Impl.Terminal

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Terminal.Packet (Stored)
open Main.Impl.Merge

private def src (read : Bool) (reg ptr : ℕ) := if read then ptr else reg
private def dst (read : Bool) (reg ptr : ℕ) := if read then reg else ptr

private def consecutive : ℕ → List (Fin 256) → Prop
  | _, [] => True
  | reg, r :: rs => r.val = reg ∧ consecutive (reg+1) rs

private theorem transfer_one {w : Window} (read : Bool) (r : Fin 256) {ptr : ℕ} {z : ℤ} {m : Memory}
    (bankLo : 232 ≤ r.val) (heapLo : 257 < ptr) (heapHi : ptr < w.hi)
    (base : m 231 = (ptr : ℤ)) (one : m 229 = 1)
    (word : m (src read r.val ptr) = z) (width : bits z ≤ (w.env 0).width) :
    let u := (m.update (dst read r.val ptr) z).update 231 ((ptr+1 : ℕ) : ℤ)
    Steps w (block [if read then .load r 231 else .store 231 r, .add 231 231 229]) m u 2 := by
  have pointer : bits (ptr : ℤ) ≤ (w.env 0).width := Main.Impl.Leaf.address_word heapHi.le
  have unit : bits (1 : ℤ) ≤ (w.env 0).width := Main.Impl.Leaf.address_word (w := w) (by omega : 1 ≤ w.hi)
  let ls : List Signed.Line := [if read then .load r 231 ptr z else .store 231 r ptr z,
    .add 231 231 229 ptr 1]
  have regHi := r.isLt
  have valid : Signed.valid w (insert 231 {dst read r.val ptr}) ls m := by
    cases read <;> simp_all [ls,src,dst,Signed.valid,Signed.Line.allowed,Signed.Line.dest,
      Signed.Line.put,Signed.Line.value,Signed.Line.add,Finsupp.update_apply] <;> omega
  obtain ⟨safe,_,eqn⟩ := Signed.trace (by omega : 256 < w.hi) valid
  have run := Steps.block _ safe
  rw [eqn] at run
  cases read <;> simpa [ls,dst,Signed.Line.add,Signed.Line.op,Signed.replay,Signed.Line.put,
    Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval] using run

/-- A single proof handles reading into scratch and writing the saved words back. -/
private theorem transfer_path (w : Window) (read : Bool) (rs : List (Fin 256)) (zs : List ℤ)
    {reg ptr : ℕ} (regs : consecutive reg rs) (len : rs.length = zs.length)
    (bankLo : 232 ≤ reg) (bankHi : reg+zs.length ≤ 256)
    (heapLo : 257 < ptr) (heapHi : ptr+zs.length ≤ w.hi)
    (m : Memory) (base : m 231 = (ptr : ℤ)) (one : m 229 = 1)
    (data : Stored m (src read reg ptr) zs) (width : ∀ z ∈ zs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w (transferHandle read rs) m u (2*zs.length) ∧
      SameOutside (insert 231 (Finset.Ico (dst read reg ptr) (dst read reg ptr+zs.length))) m u ∧
      Stored u (dst read reg ptr) zs := by
  induction rs generalizing reg ptr zs m with
  | nil =>
    cases zs with
    | nil => exact ⟨m,Steps.skip w m,SameOutside.refl _ m,by intro i hi; cases hi⟩
    | cons _ _ => simp at len
  | cons r rs ih =>
    cases zs with
    | nil => simp at len
    | cons z zs =>
      obtain ⟨bound,nextRegs⟩ := regs
      have nlen : rs.length = zs.length := by simpa using len
      simp only [List.length_cons] at bankHi heapHi
      let destAddr := dst read reg ptr
      let from_ := src read reg ptr
      let u := (m.update destAddr z).update 231 ((ptr+1 : ℕ) : ℤ)
      have loTo : 232 ≤ destAddr := by cases read <;> simp [destAddr,dst] <;> omega
      have first := transfer_one (w := w) read r (by omega) heapLo (by omega) base one
        (by simpa [bound] using Main.Impl.Terminal.Packet.head data) (width _ List.mem_cons_self)
      have step : Steps w (block [if read then .load r 231 else .store 231 r, .add 231 231 229]) m u 2 := by
        simpa only [bound] using first
      have keep (i : ℕ) (hp : i ≠ 231) (ht : i ≠ destAddr) : u i = m i := by
        simp [u,Finsupp.update_apply,hp,ht]
      have nextSrc : src read (reg+1) (ptr+1) = from_+1 := by cases read <;> rfl
      have nextDst : dst read (reg+1) (ptr+1) = destAddr+1 := by cases read <;> rfl
      have tail : Stored u (src read (reg+1) (ptr+1)) zs := by
        rw [nextSrc]
        intro i hi
        have bankOrHeap : from_+1+i ≠ destAddr := by
          cases read <;> simp [from_,destAddr,src,dst] <;> omega
        rw [keep _ (by cases read <;> simp [from_,src] <;> omega) bankOrHeap]
        have hx := data (i+1) (by simpa using hi)
        change m (from_+(i+1)) = zs[i] at hx
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using hx
      obtain ⟨v,rest,frame,stored⟩ := ih zs (ptr := ptr+1) nextRegs nlen (by omega) (by omega) (by omega)
        (by omega) u (by simp [u]) ((keep _ (by decide) (by omega)).trans one) tail
        (fun x hx => width x (List.mem_cons_of_mem _ hx))
      rw [nextDst] at frame stored
      have firstFrame : SameOutside (insert 231 {destAddr}) m u :=
        ((SameOutside.refl (insert 231 {destAddr}) m).update (by simp) z).update (by simp) _
      refine ⟨v,by simpa [transferHandle,List.length_cons,Nat.mul_succ,Nat.add_comm] using step.seq rest,
        (firstFrame.union_trans frame).mono ?_,?_⟩
      · intro i hi
        change i ∈ insert 231 (Finset.Ico destAddr (destAddr+(zs.length+1)))
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢
        omega
      · intro i hi
        cases i with
        | zero =>
          change v destAddr = z
          rw [frame _ (by simp [Finset.mem_Ico]; omega)]
          simp [u,Finsupp.update_apply,show destAddr ≠ 231 by omega]
        | succ i =>
          simpa [destAddr,Nat.add_assoc,Nat.add_comm 1 i] using stored i (by simpa using hi)

theorem read_handle_path {p : Prices} {a : Input} {ptr : ℕ} {m : Memory}
    (lo : 257 < ptr) (hi : ptr+6 ≤ (p.window a).hi) (base : m 231 = (ptr : ℤ)) (one : m 229 = 1)
    (data : Stored m ptr (p.handle a)) :
    ∃ u, Steps (p.window a) (transferHandle true handleRegs) m u 12 ∧
      SameOutside (insert 231 (Finset.Ico 232 238)) m u ∧ Stored u 232 (p.handle a) :=
  transfer_path (p.window a) true handleRegs (p.handle a) (reg := 232) (ptr := ptr)
    (by simp [handleRegs,consecutive]) rfl (by decide) (by change 232+6 ≤ 256; decide) lo hi m base one data
    (fun _ h => p.handle_bits_zero a h)

theorem write_handle_path {p : Prices} {a : Input} {ptr : ℕ} {m : Memory}
    (lo : 257 < ptr) (hi : ptr+6 ≤ (p.window a).hi) (base : m 231 = (ptr : ℤ)) (one : m 229 = 1)
    (data : Stored m 232 (p.handle a)) :
    ∃ u, Steps (p.window a) (transferHandle false handleRegs) m u 12 ∧
      SameOutside (insert 231 (Finset.Ico ptr (ptr+6))) m u ∧ Stored u ptr (p.handle a) :=
  transfer_path (p.window a) false handleRegs (p.handle a) (reg := 232) (ptr := ptr)
    (by simp [handleRegs,consecutive]) rfl (by decide) (by change 232+6 ≤ 256; decide) lo hi m base one data
    (fun _ h => p.handle_bits_zero a h)

end LinftySVP.Layered.Enumeration.Impl.Terminal
