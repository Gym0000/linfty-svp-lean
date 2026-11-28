import LinftySVP.Layered.Impl.Terminal.CandidateKernel

/-! The membership decision and publication from the padded terminal
proposal, including the no-improvement and zero-proposal branches. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit Candidate
open scoped Classical
open private Path UpdateRegs updateWords incumbentAt proposedAt selectedAt selectedWords accepted
  membership_return memberBudget preferProposal Chosen Chosen.transfer update_room ctl_eq ctrl_frame
  ifMember read_update_new read_update_old prepare_result word_loop packet_close CopyState ReadWords
  copyCells copyScratch vec_word_count copy_frame publishUpdate UpdateRegs.one UpdateRegs.zero
  from LinftySVP.Layered.Impl.Candidate

theorem select 
    {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (size : sized w a 2 (updateWords a b v))
    (norm : coefficientBound a b v+1 ≤ (w.env 0).width)
    (bound : kernelWidth a.n (coefficientBound a b v) ≤ (w.env 0).width)
    (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (prior : m 40 = incumbentAt w a)
    (short : 0 < m 28 ↔ infNorm v < infNorm b.val) (word28 : bits (m 28) ≤ (w.env 0).width)
    (nonzero : 0 < m 29 ↔ v ≠ 0) (word29 : bits (m 29) ≤ (w.env 0).width) :
    Path w (footprint w) (preferProposal Candidate.IntegerPreimage.code) m (memberBudget a+5) (Chosen a w b v) := by
  have rr := data.room
  have above := w.above
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  by_cases better : infNorm v < infNorm b.val
  · have yes : 0 < m 28 := short.mpr better
    by_cases nv : v ≠ 0
    · obtain ⟨u,k,run,hk,fu,packet,ur,ptr,tag⟩ :=
        kernel_run a w b v m size data regs prior norm bound
      obtain ⟨z,j,test,hj,fr,out⟩ := membership_return packet ur ptr tag better nv
      have cnt : 1+(1+(k+j)) ≤ memberBudget a+5 := by omega
      exact ⟨z,_,Steps.ifTrue (r := 28) yes hi word28
        (Steps.ifTrue (r := 29) (nonzero.mpr nv) hi word29 (run.seq test)),cnt,fu.trans fr,out⟩
    · have no : ¬0 < m 29 := nonzero.not.mpr nv
      have post : Chosen a w b v m := ⟨data,regs,by simpa [selectedAt,accepted,better,nv] using prior⟩
      exact ⟨_,4,Steps.ifTrue (r := 28) yes hi word28
        (Steps.ifFalse (r := 29) no hi word29 (Steps.skip _ _)),by omega,ctrl_frame _,Chosen.transfer post⟩
  · have no : ¬0 < m 28 := short.not.mpr better
    have post : Chosen a w b v m := ⟨data,regs,by simpa [selectedAt,accepted,better] using prior⟩
    exact ⟨_,3,Steps.ifFalse (r := 28) no hi word28 (Steps.skip _ _),by omega,ctrl_frame _,Chosen.transfer post⟩

theorem publish {T : ℕ} {a : Input} {w : Window} {m : Memory} {b : Candidate a.B} {v : Vec a.n}
    (selected : Chosen a w b v m) (width : ∀ z ∈ updateWords a b v, bits z ≤ T)
    (word : 4*T+1 ≤ (w.env 0).width) :
    Path w (footprint w) publishUpdate m (16*a.n+11) (PacketData w (selectedWords a b v)) := by
  let p := selectedAt a w b v
  let xs := selectedWords a b v
  obtain ⟨data,regs,chosen⟩ := selected
  have ls : xs.length = 2*a.n := by
    unfold xs selectedWords
    split <;> exact vec_word_count _
  have room := update_room data
  have above := w.above
  have bOld : p = incumbentAt w a ∨ p = proposedAt w a := by unfold p selectedAt; split <;> simp
  have pp : w.ptr+1 ≤ p := by
    rcases bOld with h|h <;> rw [h] <;> simp only [proposedAt,incumbentAt] <;> omega
  have fits : p+2*a.n ≤ w.hi := by
    rcases bOld with h|h
    · unfold proposedAt at room
      omega
    · omega
  have read : ReadWords m p xs := by
    unfold p xs selectedAt selectedWords
    split_ifs
    · exact read_update_new data
    · exact read_update_old data
  have words (z : ℤ) (h : z ∈ xs) : bits z ≤ (w.env 0).width := by
    apply Nat.le_trans _ (show T ≤ (w.env 0).width by omega)
    apply width z
    unfold xs selectedWords at h
    split at h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  obtain ⟨u,k,start,hk,fu,len,cs⟩ := prepare_result regs data.base chosen (by omega) fits
  have seed : CopyState p (w.ptr+1) xs.length u := ls.symm ▸ cs
  have rd : ReadWords u p xs := by
    intro i hi
    rw [fu _ (by simp; omega)]
    exact read i hi
  obtain ⟨y,j,loop,hj,fy,kept⟩ := word_loop xs seed (by omega) pp (by rw [ls]; exact fits) rd words
  have finish (r : ℕ) (hr : r ≤ 4) : y r = m r :=
    (fy r (by simp [copyCells,copyScratch]; omega)).trans (fu r (by simp; omega))
  have len' : y 36 = xs.length := by
    rw [fy 36 (by simp [copyCells,copyScratch]; omega),ls]
    exact len
  obtain ⟨z,l,pub,hl,fz,out⟩ := packet_close xs ((finish 0 (by decide)).trans data.base) ((finish 1 (by decide)).trans data.brkReg)
    ((finish 2 (by decide)).trans data.top) ((finish 4 (by decide)).trans (UpdateRegs.one regs)) len'
    (by rw [ls]; omega) kept
  have f1 : ({30,31,32,36}:Finset ℕ) ⊆ footprint w :=
    fun _ h => Finset.mem_union_left _ ((by decide : ({30,31,32,36}:Finset ℕ) ⊆ Finset.range 258) h)
  have f2 : copyCells (w.ptr+1) xs.length ⊆ footprint w :=
    copy_frame (by rw [ls]; omega) (by omega)
  exact ⟨z,k+(j+l),start.seq (loop.seq pub),by rw [ls] at hj; omega,
    (fu.mono f1).trans ((fy.mono f2).trans fz),out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
