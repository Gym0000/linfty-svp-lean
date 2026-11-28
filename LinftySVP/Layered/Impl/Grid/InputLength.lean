import LinftySVP.Layered.Impl.Grid.Layout
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! The Gamma size scanner consumes the original matrix inside either C6
packet. Only the matrix dimension and pairs are read. Register zero is
shifted by the mode word and restored before the retry-budget calculation. -/

namespace LinftySVP.Layered.Main.Impl.Grid.InputLength
open Algorithm Structured Model Kit
open Gamma.InputSize (fractionWords fraction_length sumBits size_eq)
open private Gamma.InputSize.init Gamma.InputSize.twice Gamma.InputSize.finish Gamma.InputSize.scan
  Gamma.InputSize.Cursor Gamma.InputSize.Cursor.mk Gamma.InputSize.Cursor.two Gamma.InputSize.scan_run Gamma.InputSize.finish_run
  Gamma.InputSize.scanWrites from LinftySVP.Layered.Impl.Gamma.InputSize
private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "size_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,Gamma.Charge.smallBlock,
    Gamma.Charge.arithmeticFits,writesIn,evalBlock,Named.Op.lower,regAddr,Op.instruction,
    Op.writeAddress,Op.eval,Finsupp.update_apply,ite_eq_right,memoryAddresses,operands,show ctl=256 from rfl,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

structure ScanInput (w : Window) (a : Input) (m : Memory) : Prop where
  shifted : m 0 = (w.ptr+1 : ℕ)
  dim : m 5 = a.n
  len : m 8 = (2*a.n*a.n+2 : ℕ)
  one : m 9 = 1
  zero : m 10 = 0
  words : Layout.Read m (w.ptr+3) (fractionWords a.B)

def entryWrites : Finset ℕ := {0,4,5,8,9,10}

private theorem lengths (a : Input) : a.n ≤ a.S ∧ a.n*a.n ≤ a.S := by
  have x := size_eq a.B
  have square := Nat.le_mul_of_pos_right a.n a.valid.1
  change a.S = _ at x
  omega

theorem entry {w : Window} {a : Input} {mode d m} {B : ℕ}
    (data : PacketData w (Layout.payload a.B mode d) m) (view : Layout.View w a.B mode d m)
    (size : a.S+2 ≤ B) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock Machine.entry m
    Gamma.Charge.Steps w B (block Machine.entry) m u 9 ∧
      SameOutside entryWrites m u ∧ ScanInput w a u := by
  have above := w.above
  have minLen : 2 ≤ (Layout.payload a.B mode d).length := by
    simp [Layout.payload,wordsB]
  have cap := data.room
  have ptr := data.base
  have dim := view.dimension
  have p2 : ((w.ptr:ℤ)+2).toNat = w.ptr+2 := by omega
  have pw : addressBits w.ptr ≤ (w.env 0).width := ReduceBasis.addressWidth (by omega)
  have p2w : bits ((w.ptr:ℤ)+2) ≤ (w.env 0).width := by
    rw [show (w.ptr:ℤ)+2 = ((w.ptr+2 : ℕ):ℤ) by simp]
    exact ReduceBasis.addressWidth (by omega)
  have sq := lengths a
  have wd (v : ℕ) (h : v ≤ a.S) : addressBits v ≤ B :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have nw := wd _ sq.1
  have sqw : bits ((a.n:ℤ)*a.n) ≤ B := by rw [← Nat.cast_mul]; exact wd _ sq.2
  have twoSq : bits ((a.n:ℤ)*a.n*2) ≤ (w.env 0).width := by
    have h := size_eq a.B
    change a.S = _ at h
    rw [show (a.n:ℤ)*a.n*2 = ((a.n*a.n*2:ℕ):ℤ) by push_cast; rfl]
    exact (wd _ (by omega)).trans fit
  have two : bits (2:ℤ) ≤ B := by change 2 ≤ B; omega
  have one : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; omega
  have far (i : ℕ) (h : i ≤ 256) : w.ptr ≠ i := by omega
  have loc (i : ℕ) (h : i ≤ 256) : w.ptr+2 ≠ i := by omega
  let u := evalBlock Machine.entry m
  have path : Gamma.Charge.Steps w B (block Machine.entry) m u 9 := by
    apply Gamma.Charge.Steps.block <;> unfold Machine.entry <;> size_step
  have fr : SameOutside entryWrites m u := evalBlock_frame (ops := Machine.entry) (by unfold Machine.entry entryWrites; size_step)
  refine ⟨path,fr,?_,?_,?_,?_,?_,?_⟩
  · unfold Machine.entry; push_cast; size_step
  · unfold Machine.entry; size_step
  · unfold Machine.entry
    simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,ptr,p2,dim,ite_eq_right,loc,far] <;> try omega
    ring
  · unfold Machine.entry; size_step
  · unfold Machine.entry; size_step
  · intro i hi
    exact (fr _ (by simp [entryWrites]; omega)).trans (view.original i hi)

theorem scan_run {w : Window} {a : Input} {m : Memory} {B : ℕ} (st : ScanInput w a m)
    (endp : w.ptr+3+(fractionWords a.B).length ≤ w.hi) (size : a.S+2 ≤ B)
    (fit : B ≤ (w.env 0).width) :
    ∃ u k, Gamma.Charge.Steps w B Gamma.InputSize.code m u k ∧ k ≤ 20*a.S+30 ∧
      SameOutside Gamma.InputSize.writes m u ∧ u 69=(a.S:ℤ) := by
  let xs := fractionWords a.B
  have length : xs.length=2*a.n*a.n := fraction_length a.B
  have total : a.S = 4*a.n.size+2+3*(a.n*a.n)+2*sumBits xs := size_eq a.B
  have room := w.above
  have room' : 256 < w.hi := by omega
  have word (i : ℕ) (h : i ≤ a.S) : addressBits i ≤ B :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have dimW := word _ (lengths a).1
  have dimBig := dimW.trans fit
  have p : bits ((w.ptr:ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_succ]; exact ReduceBasis.addressWidth (by omega)
  have cap' : w.ptr+3+xs.length ≤ w.hi := endp
  have lenW : bits (2*(a.n:ℤ)*a.n+2) ≤ (w.env 0).width := by
    rw [show 2*(a.n:ℤ)*a.n+2 = ((2*a.n*a.n+2:ℕ):ℤ) by push_cast; rfl]
    exact ReduceBasis.addressWidth (by omega)
  have dw : bits (2:ℤ) ≤ (w.env 0).width := by change 2 ≤ _; omega
  obtain ⟨base,dim,len,one,zero,src⟩ := st
  let t := evalBlock Gamma.InputSize.init m
  have safe : Gamma.Charge.Steps w B (block Gamma.InputSize.init) m t 5 := by
    apply Gamma.Charge.Steps.block <;> unfold Gamma.InputSize.init <;> size_step
  have f : SameOutside Gamma.InputSize.writes m t :=
    evalBlock_frame (ops := Gamma.InputSize.init) (by unfold Gamma.InputSize.init Gamma.InputSize.writes; size_step)
  have ts : t 70=a.n ∧ t 72=0 ∧ t 73=2 := by unfold t Gamma.InputSize.init; size_step
  have moving : t 76=(w.ptr+3:ℕ) ∧ t 77=xs.length := by
    unfold t Gamma.InputSize.init
    simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,base,len,length]
    ring
  have cw : addressBits (0+a.n.size) ≤ B := by
    rw [Nat.zero_add]; exact word _ ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (lengths a).1)
  obtain ⟨v,bits,fb,_,cnt⟩ := Gamma.Scalar.bitCount a.n 0 ts.1 ts.2.1 ((f 9 (by decide)).trans one)
    ts.2.2 room' (by omega) fit dimW cw
  have vc : v 72=(a.n.size:ℤ) := by simpa using cnt
  have bitW : addressBits a.n.size ≤ (w.env 0).width := by simpa using cw.trans fit
  let d := evalBlock Gamma.InputSize.twice v
  have twice : Gamma.Charge.Steps w B (block Gamma.InputSize.twice) v d 1 := by
    apply Gamma.Charge.Steps.block <;> unfold Gamma.InputSize.twice <;> size_step
  have fd : SameOutside ({72}:Finset ℕ) v d := evalBlock_frame (ops := Gamma.InputSize.twice) (by unfold Gamma.InputSize.twice; size_step)
  have g : SameOutside Gamma.InputSize.writes m d :=
    (f.trans (fb.mono (by decide))).trans (fd.mono (by decide))
  have cur : Gamma.InputSize.Cursor d (w.ptr+3) (2*a.n.size) xs := by
    refine Gamma.InputSize.Cursor.mk ((fd _ (by decide)).trans ((fb _ (by decide)).trans moving.1))
      ((fd _ (by decide)).trans ((fb _ (by decide)).trans moving.2)) ?_
      ((fd _ (by decide)).trans ((fb _ (by decide)).trans ts.2.2))
      ((g _ (by decide)).trans one) ((g _ (by decide)).trans zero) ?_
    · simp [d,Gamma.InputSize.twice,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,vc,two_mul]
    · intro j hj
      exact (g _ (by simp [Gamma.InputSize.writes,show ctl=256 from rfl]; omega)).trans (src j hj)
  obtain ⟨u,k,scan,fee,fr,last⟩ := Gamma.InputSize.scan_run fit (by omega) xs cur (by omega) cap' (by omega)
  have h := g.trans (fr.mono (by decide))
  have ut : u 73=2 := (fr 73 (by decide)).trans (Gamma.InputSize.Cursor.two cur)
  obtain ⟨done,ff,S⟩ := Gamma.InputSize.finish_run room' size fit ((h _ (by decide)).trans dim) ut last
  refine ⟨_,_,safe.seq (bits.seq (twice.seq (scan.seq done))),?_,h.trans ff,S⟩
  rw [length] at fee
  simp only [Nat.mul_assoc] at fee
  omega

end LinftySVP.Layered.Main.Impl.Grid.InputLength
