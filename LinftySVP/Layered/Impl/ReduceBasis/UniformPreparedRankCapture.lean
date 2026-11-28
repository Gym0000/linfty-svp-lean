import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankCopyV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankStartV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def rankCopyWords {d} (L : List (Coeff d)) := max (max 1 L.length.size) (UniformVEnumIn.coeffWords L)
def rankCopySteps (n d : ℕ) := 2+(SlideMeasure.cost n (3+SlideMeasure.cost d 6)+1)

theorem rankCaptureRun {d src dst rem T X : ℕ} (L : List (Coeff d)) (hd : 257<dst) (apart : dst+L.length*d≤ src)
    (endAt : src+L.length*d≤T) (dT : d≤T) (rT : rem≤T) (aw : T.size≤X) (words : rankCopyWords L≤X)
    (w : Window) (top : T≤w.hi) (wide : X≤(w.env 0).width)
    (f : Memory) (packed : Packed f src L) (source : f Enum.output.val=(src:ℤ)) (sv : f Rank.saved.val=(dst:ℤ))
    (countF : f Enum.length.val=(L.length:ℤ)) (dim : f rank.val=(d:ℤ)) (lit : Literals f) (rr : f Rank.remaining.val=(rem:ℤ))
    (targetF : f target.val=0) :
    ∃ b k, Steps w (seqs [block Rank.capture,Rank.copyBody,op (dec Rank.remaining)]) f b k ∧
      k≤rankCopySteps L.length d ∧ b target.val=0 := by
  have high : 257< src := by omega
  let g := evalBlock Rank.capture f
  have rd (n : ℕ) (h : n≤T) : addressBits n≤(w.env 0).width := (Nat.size_le_size h).trans (aw.trans wide)
  have lenW : addressBits L.length≤(w.env 0).width := (le_max_right ..).trans ((le_max_left ..).trans (words.trans wide))
  have zW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  have oneW : bits (1:ℤ)≤(w.env 0).width := rd 1 (by omega)
  have fp : f 241=(dst:ℤ) := sv
  have nF : f 199=(L.length:ℤ) := countF
  have safe : safeBlock w Rank.capture f := by
    simp [Rank.capture,mov,zero,facets,count,Rank.saved,Enum.length,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
      memoryAddresses,operands,Op.eval,Finsupp.update_apply,fp,nF,lit.1,zW,lenW,rd dst (by omega)] <;> omega
  have fg : SameOutside ({166,167}:Finset ℕ) f g := evalBlock_frame (by
    simp [Rank.capture,mov,facets,count,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have vals : g facets.val=(dst:ℤ) ∧ g count.val=(L.length:ℤ) := by
    simp [g,Rank.capture,mov,zero,Rank.saved,facets,count,Enum.length,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,fp,nF,lit.1]
  have data := packed.keep fg (by intro i hi; have := (Finset.mem_Ico.mp hi).1; simp; omega)
  have sg := (fg _ (by decide)).trans source
  have dg := (fg _ (by decide)).trans dim
  have lg := local_literals (fg.mono (by decide : ({166,167}:Finset ℕ)⊆locals 168)) lit
  obtain ⟨a,k,copy,fee⟩ := rankCopyRun L g high hd apart data sg vals.1 dg vals.2 lg T X endAt aw words w ⟨top,wide⟩
  obtain ⟨a',ref,ga,_⟩ := Rank.copy_path L g high hd apart data sg vals.1 dg vals.2 lg
  obtain rfl : a=a' := ref.memory copy
  have keep (r : R) (no : r.val∉Rank.copyRegs) := ga r.val (by have := r.isLt; simp [MV.words,no]; omega)
  have nr : a 243=(rem:ℤ) := (keep Rank.remaining (by decide)).trans ((fg _ (by decide)).trans rr)
  have z : a 165=0 := (keep target (by decide)).trans ((fg _ (by decide)).trans targetF)
  have oneA : a 45=1 := (keep 45 (by decide)).trans lg.2.1
  have ready : safeOp w a ((dec Rank.remaining).lower bank 0) := by
    simp [dec,Rank.remaining,one,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,nr,oneA,oneW,rd rem rT] <;> omega
  have tick := Steps.atom (dec Rank.remaining) (by simp [dec,Named.Op.lower]) ready
  let go := (Steps.block Rank.capture safe).seq (copy.seq (tick.seq (Steps.skip _ _)))
  refine ⟨_,_,go,?_,?_⟩
  · change 2+(k+(1+0))≤2+(SlideMeasure.cost L.length (3+SlideMeasure.cost d 6)+1); omega
  · simpa [dec,Rank.remaining,target,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using z

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
