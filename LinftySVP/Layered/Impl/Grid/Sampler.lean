import LinftySVP.Layered.Impl.Grid.Model
import LinftySVP.Layered.Impl.Leaf.Draw
import LinftySVP.Layered.Impl.Gamma.Charge

/-! The fixed fair-bit subroutine, including initialization of its pointers,
registers and four parameter cells. The distribution statement uses the tag
of this invocation and preserves its complete rejection law. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Sampler
open Algorithm Structured Model Kit
open Pilot.CoordinateDraw (Port Reg Params)
open scoped Classical

def port : Port → ℕ
  | .modulus => 236 | .width => 237 | .attempts => 238 | .output => 239

def footprint := Finset.Icc 236 256
def writes := Finset.Icc 236 255

def config (M R : ℕ) (positive : 0 < M) : Leaf.Draw.Parameters :=
  ⟨port,0,M,R,positive⟩

def setup : Ops :=
  [.add 236 75 10,.add 237 72 10,.add 238 68 10,.const 239 0,
   .const 240 236,.const 241 237,.const 242 238,.const 243 239,
   .const 244 0,.const 245 0,.const 246 0,.const 247 0,.const 248 0,.const 249 0,
   .const 250 0,.const 251 0,.const 252 0,.const 253 0,.const 254 0,.const 255 0]

private theorem ready {M R : ℕ} {pos : 0 < M} (m : Memory)
    (regs : ∀ i : Reg, m ((config M R pos).pilot.addr i) =
      Pilot.CoordinateDraw.initialRegs (config M R pos).pilot i)
    (cells : ∀ i : Port, m (port i) = (config M R pos).pilot.cell 0 i) :
    (Leaf.Draw.port (config M R pos)).pre () (Heap.slice footprint m) := by
  let c := (config M R pos).pilot
  let b := Pilot.CoordinateDraw.bank
  have rp : Regs b 240 (Pilot.CoordinateDraw.initialRegs c) (Heap.slice (bankFootprint b 240) m) := by
    simpa only [Regs,bankFootprint,Finset.sdiff_empty] using
      (slice_regs (bank := b) (base := 240) (holes := ∅) (fun r _ => regs r))
  have cell (i : Port) : (port i ↦ₕ c.cell 0 i) (Heap.slice {port i} m) := by
    apply Heap.slice_congr
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact cells i
  have split : footprint = bankFootprint b 240 ∪
      ({port .modulus} ∪ ({port .width} ∪ ({port .attempts} ∪ {port .output}))) := by decide
  refine ⟨rfl,?_⟩
  change (Regs b 240 (Pilot.CoordinateDraw.initialRegs c) ∗ c.cells 0) (Heap.slice footprint m)
  rw [split]
  exact slice_sep (by decide) rp (slice_sep (by decide) (cell .modulus)
    (slice_sep (by decide) (cell .width) (slice_sep (by decide) (cell .attempts) (cell .output))))

theorem setup_run {w : Window} {B M R : ℕ} {m : Memory} (pos : 0 < M) (room : 256 < w.hi)
    (zero : m 10 = 0) (modulus : m 75 = M) (clog : m 72 = Nat.clog 2 M) (tries : m 68 = R)
    (mw : M.size ≤ (w.env 0).width) (rw' : R.size ≤ (w.env 0).width) :
    let u := evalBlock setup m
    Gamma.Charge.Steps w B (block setup) m u 20 ∧ SameOutside writes m u ∧
      (Leaf.Draw.port (config M R pos)).pre () (Heap.slice footprint u) := by
  have kw : addressBits (Nat.clog 2 M) ≤ (w.env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Nat.clog_le_of_le_pow (Nat.lt_size_self M).le).trans mw)
  have hw : 8 ≤ (w.env 0).width := (show 8 ≤ w.hi.size from
    (by exact (by decide : 8 ≤ (256:ℕ).size).trans (Nat.size_le_size room.le))).trans
    (show addressBits w.hi ≤ (w.env 0).width by simp [Window.env]; omega)
  have Mw : addressBits M ≤ (w.env 0).width := mw
  have Rw : addressBits R ≤ (w.env 0).width := rw'
  have safe : safeBlock w setup m := by
    simp [setup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,zero,modulus,clog,tries,Mw,Rw,kw,show bits 0=0 from rfl,
      show bits 236=8 by decide,show bits 237=8 by decide,
      show bits 238=8 by decide,show bits 239=8 by decide]; omega
  have small : Gamma.Charge.smallBlock B setup m := by
    simp [setup,Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,Named.Op.lower,Op.instruction]
  have owns : writesIn writes setup m := by simp [writesIn,writes,setup,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Gamma.Charge.Steps.block setup safe small,evalBlock_frame owns,ready _ ?_ ?_⟩
  · intro r
    have addr (i : Reg) : (config M R pos).pilot.addr i = 240+i.ctorIdx := by cases i <;> rfl
    rw [addr]
    have addr0 (i : Fin 256) : Main.bank.address 0 i = i.val := Nat.zero_add _
    cases r <;> simp (config := {decide := true}) only [Reg.ctorIdx,config,Leaf.Draw.Parameters.pilot,port,
      Pilot.CoordinateDraw.initialRegs,evalBlock,setup,Named.Op.lower,addr0,Op.eval,Finsupp.update_apply,
      ite_true,ite_false]
  · intro i
    cases i <;> simp [setup,evalBlock,config,Leaf.Draw.Parameters.pilot,port,Params.cell,
      Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,modulus,clog,tries]

def publishTag {n} (mode : Mode) (d : GridData n) (z : ℤ) :=
  if 0 < z ∧ z.toNat-1 < (period d)^n then resultWords mode d (point d (z.toNat-1)) else [-3]

theorem draw_value {n} (mode : Mode) (S : ℕ) (d : GridData n) :
    ((draw S d).bind (afterDraw mode S d)).value = (draw S d).value.map (publishTag mode d) := by
  rw [Comp.value_bind,PMF.map]
  congr 1
  funext z
  by_cases h : 0 < z ∧ z.toNat-1 < (period d)^n <;> simp [afterDraw,publishTag,h]

end LinftySVP.Layered.Main.Impl.Grid.Sampler
