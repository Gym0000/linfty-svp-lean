import LinftySVP.Layered.Impl.Terminal.QueryScratch

/-! End-to-end first query on both nonempty and one-sided original inputs.
The outer loop's actual positive-test word is left explicit for whileMore.
The child packet is subsequently staged by the budget call's own prepare. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit
open private opened get_dimension openWrites from LinftySVP.Layered.Impl.Terminal.FirstQuery
set_option maxRecDepth 10000

private theorem bank_frame (w : Window) {d : Finset ℕ} (h : d ⊆ Finset.range 258) : d ⊆ footprint w :=
  h.trans Finset.subset_union_left

private theorem scalar_frame (w : Window) (s : ℕ) (high : w.ptr ≤ s) (room : s+9 < w.hi) :
    changed s ⊆ footprint w := by
  intro q h
  rcases Finset.mem_union.mp h with reg|cell
  · exact Finset.mem_union_left _ ((by decide : bankWrites ⊆ Finset.range 258) reg)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr (by simp at cell; omega))

def queryBound (a : Input) (b : Candidate a.B) :=
  34*a.S+7*computedDepth a.n+5*h a.n+10*a.n+370+8*(wordsB a.B).length+8*(wordsV b.val).length

theorem initial_query {a : Input} {red : Reduction} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (dom : (Request.terminal (a := a) d z xs ys b).domain red)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK)
    (live : 1 < dataWords a.n xs.length ys.length) (flag : m 4=(dataWords a.n xs.length ys.length : ℤ)) :
    ∃ u k, Steps w terminalQuery m u k ∧ k ≤ queryBound a b ∧ SameOutside (footprint w) m u ∧
      Layout.GuardReady a w d z xs ys b u := by
  let p := Request.terminal (a := a) d z xs ys b
  let s := Frame.spill p w
  let f := dataWords a.n xs.length ys.length
  have top := data.room
  have active : f ≤ w.hi := by rw [payload_length] at top; dsimp [f]; omega
  have above := w.above
  have cap : s+page a.n a.S ≤ w.hi := by have := sz.1; dsimp [s,Frame.spill,p]; omega
  have slotRoom : s+9 < w.hi := by
    have := Machine.workspace_room a (l := 0) (r := 0) (Nat.zero_le _) (Nat.zero_le _)
    simp [Machine.used,Machine.fixedSlots] at this
    omega
  obtain ⟨op,fa,st,mode⟩ := opened data.base data.head flag live active data.room
  have aPkt := Merge.StartBank.packet data (fa.mono (by decide : openWrites ⊆ Merge.StartBank.writes))
  obtain ⟨get,fb,dim⟩ := get_dimension aPkt st.one
  have bPkt := Merge.StartBank.packet aPkt (fb.mono (by decide : {40,81} ⊆ Merge.StartBank.writes))
  have rest : Restored s _ := ⟨(fb 240 (by decide)).trans st.zero,(fb 241 (by decide)).trans st.one,
    (fb 242 (by decide)).trans st.two,(fb 243 (by decide)).trans st.three,(fb 244 (by decide)).trans st.spill⟩
  obtain ⟨v,k,rate,bound,fc,pkt,price⟩ := prices_path bPkt sz dim rest
  obtain ⟨u,tail,fd,ready⟩ := Layout.remainder_path pkt dom sz wide price
  let j := 158+8*(wordsB a.B).length+8*(wordsV b.val).length
  have inside : Steps w Machine.startWork _ u (2+(k+j)) := get.seq (rate.seq tail)
  have guard := Steps.ifTrue (r := (120 : Fin 256)) (b := Machine.seqs [block Query.loadOps,
    .ifPos 121 (block (Query.chargeOps true)) (block (Query.chargeOps false))])
    (by change 0 < (evalBlock Query.openOps m) 120; rw [mode]; omega) (by (change 256 < _; omega))
    (by change bits ((evalBlock Query.openOps m) 120) ≤ _; rw [mode]; exact Merge.Rank.address_word w (by omega)) inside
  exact ⟨u,_,op.seq (guard.seq (Steps.skip w u)),by dsimp [j,queryBound]; omega,
    (fa.mono (bank_frame w (by decide))).trans ((fb.mono (bank_frame w (by decide))).trans
      ((fc.mono (scalar_frame w s (by (dsimp [s,Frame.spill]; omega)) slotRoom)).trans fd)),ready⟩

theorem original_first_guard {a : Input} {red : Reduction} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (dom : (Request.terminal (a := a) d z xs ys b).domain red)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK) (live : xs ≠ [] ∨ ys ≠ []) :
    ∃ t u k, Steps w terminalStart m t 16 ∧ 0 < t 4 ∧ bits (t 4) ≤ (w.env 0).width ∧
      Steps w terminalQuery t u k ∧ k ≤ queryBound a b ∧ SameOutside (footprint w) m t ∧
      SameOutside (footprint w) t u ∧ Layout.GuardReady a w d z xs ys b u := by
  let t := evalBlock startOps m
  obtain ⟨start,fa,ready⟩ := Start.path (Packet.read data)
  have above := w.above
  have pk : PacketData w (Request.terminal (a := a) d z xs ys b).payload t := by
    refine ⟨(fa 0 (by decide)).trans data.base,(fa 1 (by decide)).trans data.brkReg,(fa 2 (by decide)).trans data.top,
      (fa 257 (by decide)).trans data.brk,data.room,(fa _ (by simp [Start.bankWrites]; omega)).trans data.head,?_⟩
    exact fun i hi => (fa _ (by simp [Start.bankWrites]; omega)).trans (data.word i hi)
  have l : 0 < xs.length+ys.length := by
    rcases live with hx|hy
    · have := List.length_pos_iff.mpr hx; omega
    · have := List.length_pos_iff.mpr hy; omega
  have big : 1 < dataWords a.n xs.length ys.length := by
    have h := a.valid.1
    have := Nat.le_mul_of_pos_right (2*a.n) l
    unfold dataWords; omega
  have fit := pk.room
  rw [payload_length] at fit
  obtain ⟨u,k,query,paid,fb,post⟩ := initial_query pk dom sz wide big ready.guard
  exact ⟨t,u,k,start,by rw [ready.guard]; omega,
    ready.guard ▸ Merge.Rank.address_word w (by omega : dataWords a.n xs.length ys.length ≤ w.hi),
    query,paid,fa.mono (bank_frame w (by decide)),fb,post⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
