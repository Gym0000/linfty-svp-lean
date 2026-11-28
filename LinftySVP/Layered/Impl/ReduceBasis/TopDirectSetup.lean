import LinftySVP.Layered.Impl.ReduceBasis.TopQueryCharge
import LinftySVP.Layered.Impl.ReduceBasis.TopChildSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis)

def directOps : Ops := [.const 150 0,.add 3 141 150,.add 160 6 150,.add 161 7 150,.add 162 7 7,
  .add 164 5 150,.const 165 0,.const 166 0,.const 167 0,.mul 168 6 162,.add 168 5 168]

def oracleRegs (rp dst p m d : ℕ) :=
  [reg 3 rp,reg 4 dst,reg 5 p,reg 6 m,reg 7 d,reg 160 m,reg 161 d,reg 162 (2*d),
   reg 164 p,reg 165 0,reg 166 0,reg 167 0,reg 168 (p+2*m*d)]

def queryFields (fp rp dst p m d : ℕ) := [reg 3 fp,field fp queryRecord rp,field fp coeff dst,
  field fp SlideCalls.cursor p,field fp SlideCalls.rows m,field fp suffixRank d]

macro "top_load_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (SlideMemory.park_scalar ..).mpr <;> simp <;> omega))

theorem readyQuery {m d} (B : Mat m d) (rp dst p : ℕ) (u : Memory)
    (h : SlideMemory.Known (oracleRegs rp dst p m d ++ [basis p B]) u) :
    SlideQuery.Params u rp dst p m d ∧ Represents (ArrayAudit.facts (Rank.seed p B)) u := by
  simp only [oracleRegs,List.cons_append,List.nil_append,SlideMemory.known_cons,SlideMemory.known_nil,
    and_true,reg,SlideMemory.scalar_holds,SlideMemory.basis_holds] at h
  obtain ⟨rp',dst',base',m',d',rows,rank,stride,ptr,t,f,c,arena,plane⟩ := h
  refine ⟨⟨rp',dst',base',m',d'⟩,rankSeed B p u ?_ ?_ (SlideWire.toPairs _ _ _ plane)⟩
  · intro i; fin_cases i <;> simp_all [Nat.cast_mul]
  · intro i; fin_cases i <;> simp_all [Nat.cast_mul,Nat.cast_add]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
