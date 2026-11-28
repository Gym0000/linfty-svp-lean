import LinftySVP.Layered.Impl.ExactSmall.Clear
import LinftySVP.Layered.Impl.AdaptersReadback

/-! Installation of the exact-small row with a shared, fixed LLL prefix.
The prefix contract concerns only the canonical reduced basis; every
enumeration, normalization, packet and resource obligation is closed here. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm Structured Kit Model

/-- Entry and returned packets have equal length. The shared prefix must
actually leave the C5-selected reduced basis in the original window. -/
def LLLContract (N : ℕ) (t : Text) : Prop :=
  ∀ (a : Input) (_ : a.n < N) (w : Window) (m : Memory), sized w a 2 (wordsB a.B) →
    PacketData w (wordsB a.B) m →
    ∃ u k, Steps w t m u k ∧ k ≤ (C5.lll a.B).work ∧ SameOutside (footprint w) m u ∧
      PacketData w (wordsB (reduced a.B)) u

namespace WithLLL

def suffix : Text := .seq Clear.code Kernel.code
def code (t : Text) : Text := .seq t suffix

theorem suffix_run {a : Input} {w : Window} {m : Memory} (room : sized w a 2 (wordsB a.B))
    (input : PacketData w (wordsB (reduced a.B)) m) :
    ∃ u k, Steps w suffix m u k ∧
      k ≤ prepareSteps a.n + Enumerate.steps a.n + Kernel.emitSteps a.n (capacity (reduced a.B)) ∧
      SameOutside (footprint w) m u ∧ PacketData w (wordsV (C14.runSmall a.B).out) u := by
  let A := reduced a.B
  let p := Clear.tablePtr w a.n
  have sizeRoom := table_room a w room
  rw [Clear.size_words] at sizeRoom
  have hi : p+a.n*a.n ≤ w.hi := by dsimp [p,Clear.tablePtr]; omega
  have kw : (capacity A).size ≤ (w.env 0).width :=
    (envelope_width a).trans ((payload_fits_word a).trans (room.2.trans (by simp [Window.env]; omega)))
  obtain ⟨v,clear,frame,h⟩ := Clear.run A input hi kw
  have pos := a.valid.1
  have sqn : a.n ≤ a.n*a.n := by simpa only [pow_two] using Nat.le_self_pow (by decide : 2 ≠ 0) a.n
  have apart : w.ptr+1+2*a.n ≤ p := by dsimp [p,Clear.tablePtr]; omega
  obtain ⟨u,k,run,kc,keep,data⟩ := Kernel.run A (integral A) (integral_scaled A) pos
    (common_pos _) (common_capacity A) h.base h.brk h.top h.dim h.one h.zero h.matrix h.den h.data
    apart hi ((count_size_le_capacity A).trans kw) kw (row_capacity A pos)
  dsimp only [A] at kc
  refine ⟨u,_,clear.seq run,by omega,frame.trans keep,?_⟩
  rwa [C14.runSmall_point]

theorem run {N} {t : Text} (prefixRun : LLLContract N t) {a : Input} (small : a.n < N)
    {w : Window} {m : Memory} (room : sized w a 2 (wordsB a.B)) (input : PacketData w (wordsB a.B) m) :
    ∃ u k, Steps w (code t) m u k ∧ k ≤ (C14.runSmall a.B).work ∧
      SameOutside (footprint w) m u ∧ PacketData w (wordsV (C14.runSmall a.B).out) u := by
  obtain ⟨v,i,lll,ic,f,ready⟩ := prefixRun a small w m room input
  obtain ⟨u,j,tail,jc,frame,out⟩ := suffix_run room ready
  have charge := physical_paid a.B
  exact ⟨_,_,lll.seq tail,by omega,f.trans frame,out⟩

private def realize {N} {t : Text} (prefixRun : LLLContract N t) (r : Reduction) (sm : SmallSolution N)
    (a : Input) (w : Window) (smallDim : a.n < N) :
    Realization (code t) (protocol r sm a w .exactSmall) w
      (fun _ => (C14.smallSolver N).select a.B a.valid smallDim) (fun _ => (C14.runSmall a.B).work) where
  ceiling := (C14.runSmall a.B).work
  paths := by
    rintro m ⟨_,d,room,hp⟩
    obtain ⟨u,k,steps,cost,frame,data⟩ := run prefixRun smallDim room (packetData ⟨d,hp⟩)
    refine ⟨u,k,steps,cost,?_⟩
    intro _ F framed
    exact ⟨replaceSlice framed (fun _ h => packet_domain h.2) frame data.packet,cost⟩

def localCertificate (s : Image) {t : Text} (prefixRun : LLLContract s.cutoff.value t) :
    CodeCert s .exactSmall (code t) := by
  intro r sm a w q hc
  cases q
  exact (realize prefixRun r sm a w (hc.2 rfl)).certificate

end WithLLL
end LinftySVP.Layered.Main.Impl.ExactSmall
