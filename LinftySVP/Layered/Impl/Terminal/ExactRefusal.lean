import LinftySVP.Layered.Impl.Terminal.PricedPending
import LinftySVP.Layered.Impl.Terminal.LoopBudget
import LinftySVP.Layered.Impl.Terminal.BranchFrame

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit
open private stopWrites from LinftySVP.Layered.Impl.Terminal.Stop

theorem regroup {w : Window} {a b c m u k} (h : Steps w (.seq (.seq a b) c) m u k) : Steps w (.seq a (.seq b c)) m u k := by
  refine Merge.Sequence.transport ?_ h
  intro pc
  simp [lowered,Named.Stmt.lower,fragment_seq,Stmt.size,List.append_assoc,Nat.add_assoc]

theorem exact_refusal (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (x : ScanPacket) (size : sized x.w x.a 8 x.req.payload) (fit : x.Fits) {d : Catalog x} {b : Candidate x.a.B}
    {cash fee : ℕ} {m : Memory} (v : LiveData d b cash m) (report : Bool) (short : cash < fee) (cap : fee ≤ Wcap x.a.n x.a.S)
    (active : m 4=1) (phase : m (x.s+4)=(if report then 2 else 1))
    (cell : report=true → m (x.s+8)=fee) (setup : report=false → m (x.s+27)=fee) :
    ∃ u k, Steps x.w (firstBody s) m u k ∧ k ≤ 27+guardCost+7 ∧ SameOutside (footprint x.w) m u ∧ u 4=0 ∧
      End.Input x.w x.areas.incumbent (wordsV b.val) (-5) u := by
  obtain ⟨t,j,ask,bill,f,ret⟩ := priced_query s own ad gd x size fit report v.wallet v.cap cap active phase cell setup
  have denied := Nat.not_le_of_lt short
  have tag : t 25= -5 := by simpa [Budget.status,denied] using ret.statusReg
  have off : t 3=0 := by simpa [Budget.flag,denied] using ret.flagReg
  have lower := fit.low; have ⟨room,top,order⟩ := fit.spill_limit; have split := fit.split; have parent := fit.parent
  obtain ⟨u,stop,g,quit⟩ := refused_body_tail (w := x.w) (updateArm s) off tag (by omega)
  have rest : Steps x.w (.seq (livePart s) (s.part .terminalNext)) t u 7 := by rw [own.next]; exact stop
  have all := regroup (ask.seq rest)
  have saved (i : ℕ) (hi : i < (wordsV b.val).length) : u (x.areas.incumbent+i)=m (x.areas.incumbent+i) := by
    rw [vector_length] at hi
    exact (g _ (by simp [stopWrites,show ctl=256 by rfl]; omega)).trans
      (ret.saved _ (by change x.s ≤ x.areas.incumbent+i; omega) (by change x.areas.incumbent+i < x.c.ptr-1; omega) (by change x.areas.incumbent+i≠x.s+3; omega))
  have scope : stopWrites ⊆ footprint x.w := (by decide : stopWrites ⊆ Finset.range 258).trans Finset.subset_union_left
  exact ⟨u,_,all,by omega,f.trans (g.mono scope),quit,⟨(g 0 (by decide)).trans ret.parent,(g 1 (by decide)).trans ret.breakReg,
    (g 2 (by decide)).trans ret.top,(g 16 (by decide)).trans ret.incumbent,by rw [vector_length]; exact (g 18 (by decide)).trans ret.count,
    (g 25 (by decide)).trans tag,fun i hi => (saved i hi).trans (v.current fit i hi)⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
