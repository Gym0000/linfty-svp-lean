import LinftySVP.Layered.Impl.Grid.PointerTable
import LinftySVP.Layered.Impl.Grid.CompactRun
import LinftySVP.Layered.Impl.Grid.CompactPrice
import LinftySVP.Layered.Impl.Grid.Contract

/-! Charge the deterministic preparation on the original caller. Compare
both completed physical runs at a common horizon. Falling off the end
of the isolated fragment preserves its return time. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Structured Kit W06PlacedRun
open private Clock.deterministic from LinftySVP.Layered.Impl.Grid.Clock

private theorem end_time (p : Program) (s : State) (live : s.halted=false) (last : s.pc=p.length)
    (k : ℕ) {t : State} (mem : t ∈ (run p k s).support) : t.time=s.time := by
  cases k with
  | zero => obtain rfl := (PMF.mem_support_pure_iff ..).mp mem; rfl
  | succ k =>
    have done : step p s=PMF.pure {s with halted := true} := by simp [step,FasterSVP.RAM.step,live,last]
    change t ∈ ((step p s).bind (run p k)).support at mem
    have stopped : run p k {s with halted := true}=PMF.pure {s with halted := true} :=
      FasterSVP.RAM.run_halted p k {s with halted := true} rfl
    rw [done,PMF.pure_bind,stopped] at mem
    obtain rfl := (PMF.mem_support_pure_iff ..).mp mem
    rfl

private theorem after_return (p : Program) (s u : State) (k extra : ℕ) (ret : run p k s=PMF.pure u)
    (live : u.halted=false) (endpc : u.pc=p.length) {v : State} (hv : v ∈ (run p (k+extra) s).support) :
    v.time=u.time := by
  rw [run_add,ret,PMF.pure_bind] at hv
  exact end_time p u live endpc extra hv

theorem matrixPrice (r : Reduction) : MatrixPrice r := by
  intro a j w L s fit state live place
  let low := Compact.memory j w s.mem
  let front := List.replicate s.pc (.halt : Instr)
  let body := PointerTable.body
  let p := placed front body
  have base : front.length=s.pc := by simp [front]
  have len : body.length=302 := PointerTable.length
  have bodylen : body.length=(lowered MatrixCore.code).size := fragment_length .. 
  have placedText : p=front++fragment ctl (lowered MatrixCore.code) s.pc := by
    unfold p placed body PointerTable.body
    rw [base,← ReturningHorizonBounds.fragment_relocate, Nat.add_zero]
  have atPc : At p s.pc (fragment ctl (lowered MatrixCore.code) s.pc) := by
    rw [placedText]
    simpa only [Nat.zero_add,base] using (At.self (front++fragment ctl (lowered MatrixCore.code) s.pc)).right
  have plen : p.length=s.pc+(lowered MatrixCore.code).size := by rw [placedText,List.length_append,base,fragment_length]
  obtain ⟨u,k,exec,bound⟩ := Compact.run j w s.mem state
  obtain ⟨lo,_,loPc,loLive,loGo⟩ := exec (init low) rfl
  have loOn : (init low).halted=false := rfl
  have loStart : (init low).pc=0 := rfl
  have loEnd : lo.pc=body.length := by rw [loPc,loStart,Nat.zero_add,bodylen]
  have compact := loGo body loOn (At.self body) 302 (by omega)
  obtain ⟨v,k',actual,bound',_,_⟩ := MatrixCore.run j w fit s.mem state
  obtain ⟨hi,_,hiPc,hiLive,hiGo⟩ := actual s rfl
  have physical := hiGo p live atPc L place
  have hiEnd : hi.pc=p.length := hiPc.trans plen.symm
  obtain ⟨z,hz⟩ := (run p (k+k') s).support_nonempty
  have highRest := after_return p s hi k' k physical.run (hiLive live) hiEnd (by simpa only [Nat.add_comm k' k] using hz)
  have entry : PointerTypes.Rep (Compact.shift w) (PointerTypes.atEnv PointerTable.table 0) low s.mem := by
    rw [PointerTable.entry]; exact Compact.represents j w s.mem state
  obtain ⟨z0,hz0,comparison⟩ := PointerTypes.transport front body PointerTable.checked (k+k') low s
    base.symm live entry hz
  have lowRest := after_return body (init low) lo k k' compact.run (loLive loOn) loEnd hz0
  have time := comparison.time
  rw [base,highRest,lowRest] at time
  have cost := compact.time
  change lo.time ≤ 0+(Compact.window j).unit 302*k at cost
  have room := state.packet.room
  have bill := Compact.paid j w L s.pc k k' fit.2 (by omega) (by omega) bound bound'
  have final : hi.time ≤ s.time+2*w.unit L := by omega
  refine ⟨_,Clock.deterministic live (hiLive live) hiPc (fun prog hp => (hiGo prog live hp L place).run),?_⟩
  intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).mp hy; exact final

end LinftySVP.Layered.Main.Impl.Grid
