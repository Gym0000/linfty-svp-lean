import LinftySVP.Layered.Impl.Terminal.CandidateCompare
import LinftySVP.Layered.Impl.Terminal.CandidateReturn

/-! Full fixed C2 text on a represented update with *any* rational
proposal. The step bound only depends on the original input, and the parent
can retain the returned vector for its next iteration. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit Candidate
open scoped Classical
open private updateWords updatePrefix update_word_count addressWord mode_read keep_packet assessmentCells
  selectedWords accepted updateFuel memberBudget from LinftySVP.Layered.Impl.Candidate

def steps (a : Input) := updateFuel a

theorem update_run (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory)
    (size : sized w a 2 (Request.update b v).payload) (pkt : PacketData w (Request.update b v).payload m) :
    ∃ u k, Steps (padded a b v w) Candidate.code m u k ∧ k ≤ steps a ∧
      SameOutside (footprint w) m u ∧ PacketData w (wordsV (Model.update b v).val) u := by
  let e := padded a b v w
  let words_ := updateWords a b v
  have data : PacketData e words_ m := packet_padded pkt
  have sized : sized e a 2 words_ := sized_padded size
  have W := widths a b v w
  have cap := data.room; rw [show words_ = updateWords a b v from rfl,update_word_count] at cap
  have low := e.above
  have room : ctl < e.hi := by change 256 < _; omega
  have t : m (e.ptr+1)=1 := by simpa [words_,updateWords,updatePrefix] using data.word 0 (by simp [words_,updateWords,updatePrefix])
  have tagW := addressWord e (n := 1) (by omega)
  obtain ⟨u,k,mode,hk,f,flag,one⟩ := mode_read data.base t (by omega) tagW
  have original := keep_packet data f (by decide)
  have all (x : ℤ) (hx : x ∈ updateWords a b v) := words a b v hx
  obtain ⟨y,j,score,hj,g,scores,regs,ptr,less,w28,nz,w29⟩ := assessment b v original one all W.1
  obtain ⟨z,l,choice,hl,h,chosen⟩ := select sized W.2.1 W.2.2 scores regs ptr less w28 nz w29
  obtain ⟨out,i,emit,hi,fr,reply⟩ := publish chosen all W.1
  have yes := Steps.ifTrue (r := (3 : Fin 256)) (b := Candidate.seedCode) (by change 0 < u 3; rw [flag]; decide) room
    (show bits (u 3) ≤ (e.env 0).width from flag ▸ tagW) (score.seq (choice.seq emit))
  have initial : ({3,4}:Finset ℕ) ⊆ footprint e := fun _ h =>
    Finset.mem_union_left _ ((by decide : ({3,4}:Finset ℕ) ⊆ Finset.range 258) h)
  have comp : assessmentCells ⊆ footprint e := fun _ h =>
    Finset.mem_union_left _ ((by decide : assessmentCells ⊆ Finset.range 258) h)
  have result : wordsV (Model.update b v).val=selectedWords a b v := by
    unfold selectedWords accepted
    have eqn := update_words_if a b v
    by_cases h : infNorm v < infNorm b.val ∧ v ≠ 0 ∧ v ∈ lattice a.B
    · simpa only [ite_eq_left h] using eqn
    · simpa only [ite_eq_right h] using eqn
  rw [result]
  exact ⟨out,_,mode.seq yes,by unfold steps updateFuel; omega,(f.mono initial).trans ((g.mono comp).trans (h.trans fr)),
    ⟨reply.base,reply.brkReg,reply.top,reply.brk,reply.room,reply.head,reply.word⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
