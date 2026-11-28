import LinftySVP.Layered.Impl.Terminal.Groups
import LinftySVP.Layered.Impl.Merge.Ports

/-! The actual C11/C2 child ports, including a deterministic joint count on
each complete wrapped call. The updater receives a difference of the current
original occurrence IDs and the incumbent from the scanned prefix. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model Kit Moments

theorem update_width {s : Image} {r : Reduction} {a : Input} {w : Window} {d : GridData a.n}
    {z xs ys initialBest} (hc : s.available r (.terminal d z xs ys initialBest) w)
    (words : ReportWordsBound r) (b : Candidate a.B) (hb : incumbent a b)
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) :
    (Request.update b ((OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j)).widthOK := by
  obtain ⟨⟨ell,he,root⟩,hx,hy⟩ := hc.1.2.1.1
  have diff := words a d z (NodeAt.root he root) xs ys hx hy _ (List.get_mem xs i) _ (List.get_mem ys j)
  have matrix (v : ℤ) (hv : v ∈ wordsB a.B) := hc.1.2.2 v (by simp [Request.payload,hv])
  have one : bits (1 : ℤ) ≤ payloadBits a :=
    (cast_bits_le (Implementation.ClosureThreshold.Lmax_pos a.n)).trans
      ((Implementation.ClosureThreshold.Lmax_width a.n a.S).trans (by unfold payloadBits bootstrapBits; omega))
  intro v hv
  simp only [Request.payload,List.mem_append,List.mem_singleton] at hv
  rcases hv with ((hv|hv)|hv)|hv
  · exact hv ▸ one
  · exact matrix v hv
  · exact incumbent_bits a b hb v hv
  · exact diff v hv

def wrappedPort {a : Input} (p : Request a .terminal) (site : Site) (w c : Window)
    (saved : List ℤ) (input : HProp) (response : List ℤ) (charge : ℕ) : Protocol :=
  let F := parked p w c saved
  ⟨Unit,List ℤ,fun _ => staged w c (input ∗ F),fun y => resumed site w c (packet c y ∗ F),
    readPacket c,fun _ => costed (enterOps+charge+leaveOps) response⟩

private def callWire {a : Input} (p : Request a .terminal) (site : Site) (w c : Window)
    (saved : List ℤ) (input : HProp) (law : Comp (List ℤ)) : Protocol :=
  let frame := parked p w c saved
  ⟨Unit,List ℤ,fun _ => staged w c (input ∗ frame),fun y => resumed site w c (packet c y ∗ frame),
    readPacket c,fun _ => (costed enterOps ()).bind fun _ => law.bind fun y => costed leaveOps y⟩

private theorem wrap_count {α : Type} (y : α) (k : ℕ) :
    ((costed enterOps ()).bind fun _ => (costed k y).bind fun v => costed leaveOps v) =
      costed (enterOps+k+leaveOps) y := by simp [costed,Nat.add_assoc]

def workReply (left fee : ℕ) : List ℤ := if fee ≤ left then [0,(left-fee : ℕ)] else [-5]

theorem budget_call (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (calls : s.CallAt r sm .reportBudget) (a : Input) (w : Window) (p : Request a .terminal)
    (hc : s.available r p w) (size : sized w a p.levels p.payload) (left fee : ℕ)
    (hl : left ≤ Wcap a.n a.S) (hf : fee ≤ Wcap a.n a.S) (saved : List ℤ)
    (room : saved.length+1 ≤ Site.spill p*page a.n a.S) (L : ℕ) (bound : s.limit ≤ L) :
    let c := childWindow p w (Site.spill p)
    let q := Request.workCheck (a := a) left fee
    Nonempty (Component (s.call .reportBudget (s.part .guard))
      (wrappedPort p .reportBudget w c saved (q.input c) (workReply left fee) 24) w L) := by
  intro c q
  obtain ⟨_,run⟩ := calls a w p q hc size trivial trivial (Merge.work_width a hl hf)
    (by intro e; cases e) saved room L bound
  have component : Nonempty (Component (s.call .reportBudget (s.part .guard))
      (callWire p .reportBudget w c saved (q.input c) ((protocol r sm a c q).model ())) w L) := run ()
  have model : (protocol r sm a c q).model () = costed 24 (workReply left fee) := by
    change mapC _ (costed 24 (guardWork left fee)) = _
    rw [map_costed,guardWork_def]
    by_cases h : fee ≤ left <;> simp [workReply,h,answerWords]; rfl
  rw [model] at component
  simpa only [callWire,wrappedPort,wrap_count] using component

end LinftySVP.Layered.Main.Impl.Terminal
