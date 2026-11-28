import LinftySVP.Layered.Impl.ReduceBasis.MVExactReservedWindowV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideMemory SlideSteps
open ArrayAudit (facts)
open ConditionBank (code)

theorem exact_count_in {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (w : Window) (space : ctl<w.hi)
    (width : d.size ≤ (w.env 0).width) :
    WindowRun w (block [.const 150 0,.add 251 161 150]) (Represents (facts (Rank.seed p B)))
      (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount d))) := by
  intro u pre
  let os : Ops := [.const 150 0,.add 251 161 150]
  have rd : u 161=(d:ℤ) := (Rank.seeded p hp B pre).1.columns
  have addrWidth : addressBits d ≤ (w.env 0).width := width
  have enough : (blockBudget os u).fits w := by
    change 256<w.hi at space
    have zero : bits (0:ℤ)=0 := rfl
    simp [zero,os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,rd,Budget.fits,Budget.join] <;> omega
  have st := Steps.block os (safeOfFit os u (by simp [os,Named.Op.lower]) w enough)
  obtain ⟨b,go⟩ := exact_count_seed p B hp
  obtain ⟨v,_,other,_,_,post⟩ := go b.window b.fits_window u pre
  exact ⟨_,_,st,(uniqueMemory st other).symm ▸ post⟩

/-- The glue may be supplied directly by kernel rules in the caller's
window. Equivalent execution witnesses can be used for distinct windows. -/
structure WindowStages (R : UniformPreparedResources) {m d} (p : ℕ) (B : Mat m d) (top : ℕ) (w : Window) : Prop where
  registers : ctl<w.hi
  guard : d.size ≤ (w.env 0).width
  start : WindowRun w (code prefixStart)
    (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount d))) (SlideMemory.Known (loopEntry B p (p+2*m*d) d))
  flatten : WindowRun w (code ConditionProgram.flatten) (iterationInput p B d (min d d))
    (prefixOutput p B d (visitExit p B d top))
  inputs :
    let l := visitExit p B d top
    let s := conditioner B
    WindowRun w (code ConditionProgram.exactInputs) (prefixOutput p B d l)
      (fun u => Mapped.Input B s l.cursor (p+2*m*d+96) (exitFrame l m d) l.directory s.calls.length u ∧
        DirectoryBelow (exitFrame l m d) l.directory s.calls u)
  save :
    let l := visitExit p B d top
    let s := conditioner B
    WindowRun w tailFront (Mapped.Input B s l.cursor (p+2*m*d+96) (exitFrame l m d) l.directory s.calls.length)
      (PreparedInput B s (exitFrame l m d) (p+2*m*d+96) l.directory s.calls.length)
  pick : (R.atFrame B (conditioner B) (exitFrame (visitExit p B d top) m d)).fits w
  finish :
    let l := visitExit p B d top
    let s := conditioner B
    let q := exitFrame l m d
    let limit := preparedPointerLimit q (applyChange B s.out)
    WindowRun w UniformMappedTail.code (UniformMappedTail.Input B s q (p+2*m*d+96) l.directory s.calls.length limit)
      (fun _ => True)

theorem exact_window_of_stages {R : UniformPreparedResources} (rb : UniformPreparedSpec.Endpoint R)
    {m d} {p top : ℕ} {B : Mat m d} {w : Window} (hp : 257<p) (stages : WindowStages R p B top w)
    (each : ∀ j<d, WindowRun w visitText (iterationInput p B d j) (iterationInput p B d (j+1))) :
    WindowRun w ReduceBasis.exactText (Represents (facts (Rank.seed p B))) (fun _ => True) := by
  let f := p+2*m*d
  let s := conditioner B
  let l := visitExit p B d top
  let q := exitFrame l m d
  have room := exact_inputs_room f l.cursor m d (by (dsimp [f]; omega)) (visit_separation p B top)
  have pref := visit_prefix_in w p B d top hp stages.registers (by simpa using stages.guard) stages.start
    (by simpa using each) stages.flatten
  intro u h
  obtain ⟨a,i,st₁,seed⟩ := exact_count_in p B hp w stages.registers stages.guard u h
  obtain ⟨b,j,st₂,prepared⟩ := pref a seed
  obtain ⟨c,k,st₃,mat,_⟩ := stages.inputs b prepared
  obtain ⟨e,n,st₄,input⟩ := stages.save c mat
  obtain ⟨y,x,st₅,_,_,winner⟩ := (rb B s q (f+96) l.directory s.calls.length room.uHigh room.changeEnd).run w stages.pick e input
  obtain ⟨v,t,last,_⟩ := stages.finish y winner
  have eq : Grid.Link.Equiv (.seq tailFront (.seq Pick.prepared UniformMappedTail.code)) Mapped.tail := by
    intro pc
    simp only [tailFront,UniformMappedTail.code,Mapped.tail,seqs,List.foldr_cons,List.foldr_nil,
      Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,List.append_nil,List.append_assoc,Nat.add_assoc]
  exact ⟨v,_,st₁.seq ((st₂.seq st₃).seq (Grid.Link.steps eq (st₄.seq (st₅.seq last)))),trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
