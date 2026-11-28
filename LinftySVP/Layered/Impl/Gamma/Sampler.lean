import LinftySVP.Layered.Impl.Gamma
import LinftySVP.Layered.Impl.Gamma.InputSize

/-! Physical parameter cells and register initialization for the fixed
bounded sampler. All sampler cells are in the low bank. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma.Sampler
open Algorithm Structured Model Kit
open Pilot.CoordinateDraw (Port Reg Params)

def port : Port → ℕ
  | .modulus => 236
  | .width => 237
  | .attempts => 238
  | .output => 239

def params (a : Input) (p : ℕ) (hm : 0 < p^a.n-1) : Params :=
  ⟨⟨240,port,0⟩,p^a.n-1,attempts a.n a.S,hm⟩

def footprint : Finset ℕ := Finset.Icc 236 256

def ops : Ops :=
  [.add 236 75 10,.add 237 72 10,.add 238 68 10,.const 239 0,
   .const 240 236,.const 241 237,.const 242 238,.const 243 239,
   .const 244 0,.const 245 0,.const 246 0,.const 247 0,.const 248 0,.const 249 0,
   .const 250 0,.const 251 0,.const 252 0,.const 253 0,.const 254 0,.const 255 0,
   .add 15 0 8,.add 15 15 5,.add 15 15 9,.add 15 15 9]

def writes : Finset ℕ := insert 15 (Finset.Icc 236 255)

structure Input (a : Main.Input) (w : Window) (p : ℕ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  dim : m 5 = a.n
  len : m 8 = (inputWords a.B p).length
  one : m 9 = 1
  zero : m 10 = 0
  range : m 75 = ((p^a.n-1 : ℕ) : ℤ)
  bits : m 72 = Nat.clog 2 (p^a.n-1)
  trials : m 68 = attempts a.n a.S
  room : scratchStart w a.n+a.n ≤ w.hi

private theorem bits_addr (w : Window) {x : ℕ} (h : x ≤ w.hi) : addressBits x ≤ (w.env 0).width :=
  InputSize.addressWord w h

private theorem readyHeap (a : Main.Input) (p : ℕ) (hm : 0 < p^a.n-1) (m : Memory)
    (regs : ∀ i : Reg, m ((params a p hm).addr i) = Pilot.CoordinateDraw.initialRegs (params a p hm) i)
    (cells : ∀ i : Port, m (port i) = (params a p hm).cell 0 i) :
    Pilot.CoordinateDraw.pre (params a p hm) (p^a.n-1,attempts a.n a.S) (Heap.slice footprint m) := by
  let c := params a p hm
  let bank := Pilot.CoordinateDraw.bank
  have bankRep : Regs bank 240 (Pilot.CoordinateDraw.initialRegs c)
      (Heap.slice (bankFootprint bank 240) m) := by
    simpa only [Regs,bankFootprint,Finset.sdiff_empty] using
      (slice_regs (bank := bank) (base := 240) (holes := ∅) (fun i _ => regs i))
  have cell (i : Port) : (port i ↦ₕ c.cell 0 i) (Heap.slice {port i} m) := by
    apply Heap.slice_congr
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact cells i
  have split : footprint = bankFootprint bank 240 ∪
      ({port .modulus} ∪ ({port .width} ∪ ({port .attempts} ∪ {port .output}))) := by decide
  refine ⟨rfl,?_⟩
  change (Regs bank 240 (Pilot.CoordinateDraw.initialRegs c) ∗ c.cells 0) (Heap.slice footprint m)
  rw [split]
  exact slice_sep (by decide) bankRep
    (slice_sep (by decide) (cell .modulus)
      (slice_sep (by decide) (cell .width) (slice_sep (by decide) (cell .attempts) (cell .output))))

theorem initialize_run {a : Main.Input} {w : Window} {b p : ℕ} {m : Memory}
    (hm : 0 < p^a.n-1) (e : Input a w p m)
    (rangeWidth : addressBits (p^a.n-1) ≤ (w.env 0).width)
    (trialWidth : addressBits (attempts a.n a.S) ≤ (w.env 0).width) :
    let u := evalBlock ops m
    Charge.Steps w b (block ops) m u 24 ∧ SameOutside writes m u ∧
      u 15 = scratchStart w a.n ∧
      Pilot.CoordinateDraw.pre (params a p hm) (p^a.n-1,attempts a.n a.S) (Heap.slice footprint u) := by
  let n := a.n
  let len := (inputWords a.B p).length
  have lenEq : len = 2*n*n+2 := input_length a.B p
  have top := e.room
  rw [scratchStart] at top
  change w.ptr+3+n+(1+2*n*n)+n ≤ w.hi at top
  have above := w.above
  have word (j : ℕ) (hj : j ≤ w.hi) : addressBits j ≤ (w.env 0).width := bits_addr w hj
  have lenWord : addressBits len ≤ (w.env 0).width := word len (by omega)
  have ptrWord : addressBits w.ptr ≤ (w.env 0).width := word w.ptr (by omega)
  have ptrO : bits ((w.ptr : ℤ)+len) ≤ (w.env 0).width := by
    rw [← Int.natCast_add]; exact word _ (by omega)
  have ptrN : bits ((w.ptr : ℤ)+len+n) ≤ (w.env 0).width := by
    rw [← Int.natCast_add,← Int.natCast_add]; exact word _ (by omega)
  have ptrN1 : bits ((w.ptr : ℤ)+len+n+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+len+n+1 = ((w.ptr+len+n+1 : ℕ) : ℤ) by push_cast; rfl]
    exact word _ (by omega)
  have oneWord : bits (1 : ℤ) ≤ (w.env 0).width := word 1 (by omega)
  have zeroWord : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have constants : 8 ≤ (w.env 0).width := (show 8 ≤ addressBits 239 by decide).trans (word 239 (by omega))
  have cl : Nat.clog 2 (p^a.n-1) ≤ addressBits (p^a.n-1) :=
    Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  have clogWord : addressBits (Nat.clog 2 (p^a.n-1)) ≤ (w.env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (cl.trans rangeWidth)
  have e0 := e.base
  have e5 : m 5 = (n : ℤ) := e.dim
  have e8 : m 8 = (len : ℤ) := e.len
  have e9 := e.one
  have e10 := e.zero
  have e75 := e.range
  have e72 := e.bits
  have e68 := e.trials
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,e0,e5,e8,e9,e10,e75,e72,e68,rangeWidth,trialWidth,clogWord,
      (word n (by omega)),lenWord,ptrWord,ptrO,ptrN,ptrN1,oneWord,zeroWord,
      show bits (236 : ℤ) = 8 by decide,show bits (237 : ℤ) = 8 by decide,
      show bits (238 : ℤ) = 8 by decide,show bits (239 : ℤ) = 8 by decide]
    omega
  have owns : writesIn writes ops m := by
    simp [ops,writesIn,writes,Named.Op.lower,bank,Op.writeAddress]
  let u := evalBlock ops m
  have linear : Charge.smallBlock b ops m := by
    simp [ops,Charge.smallBlock,Charge.arithmeticFits,Named.Op.lower,Op.instruction]
  refine ⟨Charge.Steps.block ops safe linear,evalBlock_frame owns,?_,readyHeap a p hm u ?_ ?_⟩
  · simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,e0,e5,e8,e9,
      scratchStart, lenEq]
    ring
  · intro r
    have h (i : Reg) : (params a p hm).addr i = 240+i.ctorIdx := by cases i <;> rfl
    rw [h]
    have ba (i : Fin 256) : Main.bank.address 0 i = i.val := Nat.zero_add _
    cases r <;>
      simp (config := {decide := true}) only [Reg.ctorIdx,u,ops,params,port,
        Pilot.CoordinateDraw.initialRegs,evalBlock,Named.Op.lower,ba,Op.eval,Finsupp.update_apply,
        ite_true,ite_false]
  · intro i
    cases i <;> simp [u,ops,params,port,Params.cell,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,e75,e72,e68,e10]

theorem top_eq {a : Main.Input} {p : ℕ} (hm : 0 < p^a.n-1) : (params a p hm).top = 257 := by
  rfl

/-- The same sampler law preserves each cell outside its owned bank. -/
theorem frames (c : Params) (base : c.base = 240) {s : State}
    (entry : Pilot.CoordinateDraw.pre c (c.m,c.r) (Heap.slice footprint s.mem))
    {z : ℕ × State} (hz : z ∈ ((Draw.execution c base).law s).support) :
    SameOutside footprint s.mem z.2.mem ∧
      Pilot.CoordinateDraw.decode c z.2.mem ∈
        (Pilot.CoordinateDraw.model (c.m,c.r)).value.support := by
  have h := Draw.refinesAtPrice c base 0
  refine ⟨?_, h.supported (c.m,c.r) s emp (by simpa using ⟨footprint,entry⟩) z hz⟩
  intro i hi
  have cell : (i ↦ₕ s.mem i) (Heap.slice {i} s.mem) := by
    apply Heap.slice_congr
    simp
  have start : holds (Pilot.CoordinateDraw.pre c (c.m,c.r) ∗ (i ↦ₕ s.mem i)) s.mem :=
    ⟨_, slice_sep (by simpa using hi) entry cell⟩
  exact point_value (holds_right (h.represents _ s _ start z hz))

end LinftySVP.Layered.Main.Impl.Gamma.Sampler
