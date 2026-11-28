import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedChildV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertListV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

def tickParts := [block [inc Layer.index,dec Layer.remaining],.ifPos Layer.remaining .skip (op (inc ledger))]
def tickWords (i k ops : ℕ) := max 1 (max i.size (max (k+1).size ops.size))

theorem layerTick {w : Window} {a : Memory} (i k ops : ℕ) (cap : 257≤ w.hi) (wide : tickWords i k ops≤(w.env 0).width)
    (ix : a 209=(i:ℤ)) (len : a 210=((k+1:ℕ):ℤ)) (cash : a 216=(ops:ℤ)) (oneA : a 45=1) (targetA : a 165=0) :
    ∃ u j, Steps w (seqs tickParts) a u j ∧ j≤6 ∧ u 165=0 := by
  let os : Ops := [inc Layer.index,dec Layer.remaining]
  let b := evalBlock os a
  change max 1 (max i.size (max (k+1).size ops.size))≤(w.env 0).width at wide
  have oneW : bits (1:ℤ)≤(w.env 0).width := by change 1≤_; omega
  have lenW : bits ((k:ℤ)+1)≤(w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using (by (change (k+1).size≤_; omega))
  have ok : safeBlock w os a := by
    simp [os,inc,dec,Layer.index,Layer.remaining,one,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,
      operands,Op.eval,Finsupp.update_apply,ix,len,oneA,oneW,lenW,show addressBits i≤_ from (le_max_left ..).trans ((le_max_right ..).trans wide)] <;> omega
  have fr : SameOutside ({209,210}:Finset ℕ) a b := evalBlock_frame (by simp [os,inc,dec,Layer.index,Layer.remaining,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have remaining : b Layer.remaining.val=(k:ℤ) := by simp [b,os,inc,dec,Layer.index,Layer.remaining,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,len,oneA]
  have tf := (fr 165 (by decide)).trans targetA
  have guard : bits (b Layer.remaining.val)≤(w.env 0).width := remaining ▸
    (Nat.size_le_size (Nat.le_succ k)).trans (by change (k+1).size≤_; omega)
  by_cases hit : 0<b Layer.remaining.val
  · exact ⟨_,_,(Steps.block os ok).seq ((Steps.ifTrue hit cap guard (Steps.skip _ _)).seq (Steps.skip _ _)),by decide,tf⟩
  · have ob : b 216=(ops:ℤ) := (fr 216 (by decide)).trans cash
    have oneB := (fr 45 (by decide)).trans oneA
    have add : safeOp w b ((inc ledger).lower bank 0) := by
      simp [inc,ledger,one,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ob,oneB,oneW,
        show addressBits ops≤_ from (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans wide))] <;> omega
    refine ⟨_,_,(Steps.block os ok).seq ((Steps.ifFalse hit cap guard (Steps.atom _ (by simp [inc,Named.Op.lower]) add)).seq (Steps.skip _ _)),by decide,?_⟩
    simpa [inc,ledger,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl] using tf

noncomputable def layerNextWords {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i k : ℕ) (A : Table (r+1)) (ops pk : ℕ) :=
  let en := Layer.neighborResult B V i
  let ins := Layer.inserted B V i A
  max (childWords B V i ops pk) (max (insertWords B A i (ops+en.localOps) (max pk en.peak) en.out)
    (tickWords i k (ops+en.localOps+ins.localOps)))

noncomputable def layerNextSteps {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n i : ℕ) (A : Table (r+1)) (ops pk : ℕ) :=
  let en := Layer.neighborResult B V i
  childSteps B V p s vp tb n i ops pk+(insertSteps B A i (ops+en.localOps) (max pk en.peak) en.out+6)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
