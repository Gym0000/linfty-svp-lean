import LinftySVP.Layered.Impl.Grid.Initial

namespace LinftySVP.Layered.Main.Impl.Grid.Headers
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
set_option maxHeartbeats 900000

structure Fields {a : Input} {mode d} (w : Window) (m : Memory) : Prop where
  attempts : m 174=Model.attempts a.n a.S
  zero : m 175=0
  one : m 176=1
  two : m 177=2
  dim : m 178=a.n
  square : m 179=(a.n*a.n:ℕ)
  modeWord : m 180=Layout.tag mode
  original : m 181=(w.ptr+3:ℕ)
  modulus : m 182=Layout.gammaBase w a.n
  reduced : m 183=Layout.matrixBase w a.n
  scale : m 184=Layout.scaleBase w a.n
  start : m 187=Layout.scratch w a.B mode d

def writes := Finset.Icc 174 187

theorem keepPacket {a : Input} {mode d w m u} (p : PacketData w (Layout.payload a.B mode d) m)
    (fr : SameOutside writes m u) : PacketData w (Layout.payload a.B mode d) u := by
  have high := w.above
  have far (j : ℕ) (h : 187 < j) := fr j (by simp [writes]; omega)
  exact ⟨(fr _ (by decide)).trans p.base,(fr _ (by decide)).trans p.brkReg,(fr _ (by decide)).trans p.top,
    (far 257 (by decide)).trans p.brk,p.room,(far _ (by omega)).trans p.head,fun i hi =>
      (far _ (by omega)).trans (p.word i hi)⟩

theorem geometry {a : Input} {mode d w m} (p : PacketData w (Layout.payload a.B mode d) m) :
    Layout.scaleBase w a.n+2 ≤ Layout.scratch w a.B mode d ∧ Layout.scratch w a.B mode d ≤ w.hi := by
  have basis (A : RationalBasis a.n) : (wordsB A).length=1+2*a.n*a.n := by
    change (a.n :: (Gamma.InputSize.fractionWords A) : List ℤ).length=_
    simp [Gamma.InputSize.fraction_length,Nat.add_comm]
  have first : Layout.scaleBase w a.n+2 ≤ Layout.scratch w a.B mode d := by
    simp [Layout.scaleBase,Layout.matrixBase,Layout.gammaBase,Layout.scratch,Layout.payload,
      gammaWords,List.length_ofFn,basis,wordsQ]
    omega
  exact ⟨first,p.room⟩

private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "head_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [Machine.move,safeBlock,safeOp,
    Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,writesIn,evalBlock,Named.Op.lower,regAddr,
    Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,ite_eq_right,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem readback {a : Input} {mode d} {w : Window} {m : Memory}
    (ready : Initial.Ready (a := a) (mode := mode) (d := d) w m) :
    Fields (a := a) (mode := mode) (d := d) w (evalBlock Machine.headers m) := by
  let p := w.ptr
  let n := a.n
  have a0 : m 0=(p:ℤ) := ready.packet.base
  have d5 : m 5=(n:ℤ) := ready.dim
  have d68 := ready.tries
  have br := ready.packet.brkReg
  have atBreak : m 257=(Layout.scratch w a.B mode d:ℤ) := ready.packet.brk
  have flag := (Layout.read a.B d ready.packet).modeWord
  change m (p+1)=Layout.tag mode at flag
  have above : 257<p := w.above
  have far (i j : ℕ) (i0 : i ≤ 256) (j0 : p ≤ j) : i ≠ j := by omega
  have loc (i : ℕ) (h : i ≤ 256) : p+1 ≠ i := by omega
  have neq (i : ℕ) (h : i ≤ 256) : p ≠ i := by omega
  constructor
  all_goals simp only [Machine.headers,Machine.move,evalBlock,Named.Op.lower,regAddr,Op.eval,
    Finsupp.update_apply,ite_eq_left,ite_eq_right,Nat.reduceAdd,Nat.reduceSub,reduceCtorEq,
    a0,d5,d68,br,Int.toNat_natCast,add_zero,(by omega),flag,atBreak] <;>
    simp (disch := omega) [Layout.scaleBase,Layout.matrixBase,Layout.gammaBase,
      a0,d5,d68,br,atBreak,(by omega),flag,loc,far,neq,p,n,Layout.scratch] <;> ring

theorem run {a : Input} {mode d} {w : Window} {m : Memory} {B : ℕ}
    (ready : Initial.Ready (a := a) (mode := mode) (d := d) w m)
    (dw : a.n.size ≤ B) (sw : (a.n*a.n).size ≤ B) (two : 2 ≤ B) (fit : B ≤ (w.env 0).width)
    (tw : (attempts a.n a.S).size ≤ (w.env 0).width) :
    let u := evalBlock Machine.headers m
    Gamma.Charge.Steps w B (block Machine.headers) m u 17 ∧ SameOutside writes m u ∧
      Fields (a := a) (mode := mode) (d := d) w u := by
  let p := w.ptr
  let n := a.n
  have a0 : m 0=(p:ℤ) := ready.packet.base
  have d5 : m 5=(n:ℤ) := ready.dim
  have d68 := ready.tries
  have br := ready.packet.brkReg
  have atBreak : m 257=(Layout.scratch w a.B mode d:ℤ) := ready.packet.brk
  have flag := (Layout.read a.B d ready.packet).modeWord
  change m (p+1)=Layout.tag mode at flag
  have above : 257 < p := w.above
  have ⟨lo,hi⟩ := geometry ready.packet
  have endp : p+3+2*n*n+n+2+2*n*n+2 ≤ w.hi := lo.trans hi
  have reg : 257 < w.hi := by omega
  have far (i j : ℕ) (i0 : i ≤ 256) (j0 : p ≤ j) : i ≠ j := by omega
  have loc (i : ℕ) (h : i ≤ 256) : p+1 ≠ i := by omega
  have neq (i : ℕ) (h : i ≤ 256) : p ≠ i := by omega
  have p1 : ((p:ℤ)+1).toNat=p+1 := by omega
  have p1' : p+1 ≤ w.hi := by omega
  have asNat (x : ℕ) (h : x ≤ w.hi) : bits (x:ℤ) ≤ (w.env 0).width := addressWidth h
  have dow : addressBits n ≤ B := dw
  have squ : bits ((n:ℤ)*(n:ℤ)) ≤ B := by rw [← Nat.cast_mul]; exact sw
  have dbl : bits ((n:ℤ)*n*2) ≤ (w.env 0).width := by
    rw [show (n:ℤ)*n*2=((2*n*n:ℕ):ℤ) by push_cast; ring]
    exact asNat _ (by omega)
  have wt : addressBits (attempts a.n a.S) ≤ (w.env 0).width := tw
  have fl : bits (Layout.tag mode) ≤ (w.env 0).width := by cases mode <;> change _ ≤ _ <;> simp [Layout.tag,bits,FasterSVP.RAM.bits]; omega
  have wBreak : bits (Layout.scratch w a.B mode d : ℤ) ≤ (w.env 0).width := asNat _ hi
  have wbr : addressBits (Layout.scratch w a.B mode d) ≤ (w.env 0).width := wBreak
  have pointer (x : ℕ) (h : p+x ≤ w.hi) : bits ((p:ℤ)+x) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]; exact asNat _ h
  have w0 : addressBits p ≤ (w.env 0).width := asNat _ (by omega)
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := asNat 1 (by omega)
  have w2 : bits (2:ℤ) ≤ B := two
  have w257 : bits (257:ℤ) ≤ (w.env 0).width := asNat 257 (by omega)
  have c1 : bits ((p:ℤ)+1) ≤ (w.env 0).width := pointer 1 (by omega)
  have c2 : bits ((p:ℤ)+2) ≤ (w.env 0).width := pointer 2 (by omega)
  have c3 : bits ((p:ℤ)+2+1) ≤ (w.env 0).width := by rw [add_assoc]; exact pointer 3 (by omega)
  have addressEq : (p:ℤ)+2+1+n*n*2 = ((p+3+2*n*n:ℕ):ℤ) := by push_cast; ring
  have c4 := asNat (p+3+2*n*n) (by omega)
  have c5 := asNat (p+3+2*n*n+n) (by omega)
  have c6 := asNat (p+3+2*n*n+n+2) (by omega)
  have c7 := asNat (p+3+2*n*n+n+2+2*n*n) (by omega)
  have addr5 : (p:ℤ)+2+1+n*n*2+n=((p+3+2*n*n+n:ℕ):ℤ) := by push_cast; ring
  have addr6 : (p:ℤ)+2+1+n*n*2+n+2=((p+3+2*n*n+n+2:ℕ):ℤ) := by push_cast; ring
  have addr7 : (p:ℤ)+2+1+n*n*2+n+2+n*n*2=((p+3+2*n*n+n+2+2*n*n:ℕ):ℤ) := by push_cast; ring
  have c4i := c4; push_cast at c4i
  have c5i := c5; push_cast at c5i
  have c6i := c6; push_cast at c6i
  have c7i := c7; push_cast at c7i
  have s4 : bits ((p:ℤ)+2+1+n*n*2) ≤ (w.env 0).width := addressEq ▸ c4
  have s5 : bits ((p:ℤ)+2+1+n*n*2+n) ≤ (w.env 0).width := addr5 ▸ c5
  have s6 : bits ((p:ℤ)+2+1+n*n*2+n+2) ≤ (w.env 0).width := addr6 ▸ c6
  have safe : safeBlock w Machine.headers m := by
    unfold Machine.headers; head_step
  have cheap : Gamma.Charge.smallBlock B Machine.headers m := by unfold Machine.headers; head_step
  have touched : writesIn writes Machine.headers m := by unfold Machine.headers writes; head_step
  exact ⟨Gamma.Charge.Steps.block _ safe cheap,evalBlock_frame touched,readback ready⟩

end LinftySVP.Layered.Main.Impl.Grid.Headers
