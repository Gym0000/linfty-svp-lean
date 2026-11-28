import LinftySVP.Layered.Impl.Terminal.Start
import LinftySVP.Layered.Impl.Terminal.End
import LinftySVP.Layered.Impl.Terminal.Groups

/-! The frozen terminal entry on two empty input lists, with arbitrary code in
the unvisited loop body and an arbitrary frame outside the terminal window. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Empty
open Algorithm Structured Model Kit

theorem model {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n) (b : Candidate B) :
    terminal d z [] [] b = costed (overhead n (inputSize B)) ⟨b,none⟩ := by
  have fit : overhead n (inputSize B) ≤ Wcap n (inputSize B) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  rw [terminal,terminalWith_eq]
  have nilGroups : Search.Terminal.labelGroups (Moments.OccurrenceList.ofList ([] : List (Vec n)))
      (Moments.OccurrenceList.ofList []) (label B d.gamma z) = [] := by
    let nils := Moments.OccurrenceList.ofList ([] : List (Vec n))
    have empty : Search.Terminal.taggedIds nils nils = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [Search.Terminal.taggedIds,List.length_append,List.length_map,List.length_finRange]
      rfl
    change Search.Terminal.groups _ (Search.Terminal.taggedIds nils nils) = []
    rw [Search.Terminal.groups,empty,List.mergeSort_nil,Search.Terminal.runs]
  simp only [groupedRun,List.length_nil,Nat.add_zero,Nat.one_mul,ite_eq_left fit,nilGroups,
    List.foldl_nil,Nat.add_zero]

private def body (s : Image) : Text :=
  .seq (s.part .terminalQuery) (.seq (s.invoke .reportBudget (s.part .guard))
    (.seq (Image.whenLive (.seq (s.part .terminalReport)
      (Image.whenLive (s.invoke .reportUpdate (s.part .candidate))))) (s.part .terminalNext)))

def code (s : Image) : Text := .seq terminalStart (.seq (.whilePos 4 (body s)) terminalEnd)

theorem text_eq (s : Image) (start : s.part .terminalStart = terminalStart)
    (finish : s.part .terminalEnd = terminalEnd) : s.text .terminal = code s := by
  change Named.Stmt.seq (s.part .terminalStart) (.seq (.whilePos 4 (body s)) (s.part .terminalEnd)) = _
  rw [start,finish]
  rfl

private theorem fee_bound (a : Input) : 8*(2*a.n)+31 ≤ overhead a.n a.S := by
  have h := Nat.le_self_pow (by decide : 128 ≠ 0) (a.n+a.S+1)
  change _ ≤ 10^60*(a.n+a.S+1)^128
  omega

private theorem path (s : Image) {w : Window} (a : Input) (d : GridData a.n) (z : Vec a.n)
    (b : Candidate a.B) {m : Memory} (data : PacketData w (.terminal (a := a) d z [] [] b : Request a _).payload m)
    (width : ∀ x ∈ wordsV b.val, bits x ≤ (w.env 0).width) :
    ∃ u, Steps w (code s) m u (8*(2*a.n)+31) ∧ SameOutside (footprint w) m u ∧
      PacketData w (0::wordsV b.val) u := by
  let src := Packet.bestPtr w a.n 0 0
  have inp := Packet.read data
  obtain ⟨first,bank,ready⟩ := Start.path inp
  let v := evalBlock startOps m
  have guard : v 4 = 0 := by simpa [v,dataWords] using ready.guard
  have room : src+2*a.n ≤ w.hi := inp.room
  have lo : w.ptr+2 ≤ src := Packet.source_room ..
  have above := w.above
  have ctrl : ctl < w.hi := by change 256 < w.hi; omega
  have stop := Steps.whileDone (r := (4 : Fin 256)) (body := body s) (w := w) (m := v)
    (by simp [guard]) ctrl (by rw [show (4 : Fin 256).val = 4 by rfl,guard]; exact Nat.zero_le _)
  let t := v.update ctl 1
  have same (i : ℕ) (ne : i ≠ 256) : t i = v i := by simp [t,Finsupp.update_apply,show ctl = 256 by rfl,ne]
  have e : End.Input w src (wordsV b.val) 0 t :=
    ⟨(same 0 (by decide)).trans ready.base,(same 1 (by decide)).trans ready.breakReg,
      (same 2 (by decide)).trans ready.top,(same 16 (by decide)).trans ready.source,
      (same 18 (by decide)).trans (by simpa [vector_length] using ready.count),
      (same 25 (by decide)).trans ready.tag,fun i hi => (same _ (by omega)).trans (ready.words i hi)⟩
  obtain ⟨u,last,frame,out⟩ := end_path e lo (by simpa [vector_length] using room) width (Nat.zero_le _)
  have sub : Start.bankWrites ⊆ footprint w := by
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans (by decide)))
  have total : 16+(3+(8*(wordsV b.val).length+12)) = 8*(2*a.n)+31 := by rw [vector_length]; omega
  exact ⟨u,total ▸ first.seq (stop.seq last),
    ((bank.mono sub).update (by simp [footprint,show ctl = 256 by rfl]) 1).trans frame,out⟩

private def realization (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (b : Candidate a.B)
    (hc : s.available r (.terminal d z [] [] b) w) :
    Realization (code s) (protocol r sm a w (.terminal d z [] [] b)) w
      (fun _ => 0::wordsV b.val) (fun _ => overhead a.n a.S) where
  ceiling := 8*(2*a.n)+31
  paths m entry := by
    obtain ⟨_,heap,sized,rep⟩ := entry
    have wide : payloadBits a ≤ (w.env 0).width := (payload_fits_word a).trans (sized.2.trans (by simp [Window.env]; omega))
    have ww := incumbent_bits a b hc.1.2.1.2
    obtain ⟨u,h,same,out⟩ := path s a d z b (packetData ⟨heap,rep⟩) (fun x hx => (ww x hx).trans wide)
    exact ⟨u,_,h,le_rfl,fun _ F hf =>
      ⟨replaceSlice hf (fun _ own => packet_domain own.2) same out.packet,fee_bound a⟩⟩

def certificate (s : Image) (start : s.part .terminalStart = terminalStart)
    (finish : s.part .terminalEnd = terminalEnd) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (b : Candidate a.B)
    (hc : s.available r (.terminal d z [] [] b) w) :
    Certificate (s.text .terminal) (protocol r sm a w (.terminal d z [] [] b)) :=
  (text_eq s start finish).symm ▸ (realization s r sm a w d z b hc).certificate

private theorem transport {t u : Text} {p : Protocol} {c : Certificate t p} {w : Window} {L : ℕ}
    (eqn : t = u) (h : Contract c w L) : Contract (eqn ▸ c : Certificate u p) w L := by
  cases eqn
  exact h

theorem contract (s : Image) (start : s.part .terminalStart = terminalStart)
    (finish : s.part .terminalEnd = terminalEnd) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n) (b : Candidate a.B)
    (hc : s.available r (.terminal d z [] [] b) w) (L : ℕ) :
    Contract (certificate s start finish r sm a w d z b hc) w L := by
  have actual := (realization s r sm a w d z b hc).contract L (by
    intro _
    simp only [protocol,wireAt,wire,model,map_costed]
    rfl) (packet_unique w)
  exact transport (text_eq s start finish).symm actual

end LinftySVP.Layered.Main.Impl.Terminal.Empty
