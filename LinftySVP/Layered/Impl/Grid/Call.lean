import LinftySVP.Layered.Impl.Grid.SuccessFee
import LinftySVP.Layered.Impl.Grid.Workspace

/-! A shared representation of the two frozen requests. The shift branch
recovers the particular scale and reduced basis of its active root. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Structured Model Kit
open private Domain.inputs from LinftySVP.Layered.Impl.Grid.Domain

structure Call (r : Reduction) (a : Input) where
  mode : Mode
  g : Model.Gamma a.n
  ell : ℚ
  scale : ell ∈ scaleGrid a.B a.valid.1
  reduced : ReducedAt r a ell g
  words : WordBound a (Layout.payload a.B mode (rootData a.B g ell))

namespace Call
variable {r : Reduction} {a : Input}
def data (j : Call r a) := rootData a.B j.g j.ell
def payload (j : Call r a) := Layout.payload a.B j.mode j.data
def levels (j : Call r a) : ℕ := match j.mode with | .root => 4 | .shift => 3

def port (j : Call r a) (w : Window) : Protocol :=
  ⟨Unit,List ℤ,fun _ => localPre w a j.levels j.payload,packet w,readPacket w,
    fun _ => (draw a.S j.data).bind (afterDraw j.mode a.S j.data)⟩

theorem input {j : Call r a} {w : Window} {m : Memory} (h : (j.port w).entry m) :
    sized w a j.levels j.payload ∧ PacketData w j.payload m := by
  obtain ⟨_,d,fit,stored⟩ := h
  exact ⟨fit,packetData ⟨d,stored⟩⟩

theorem root_port (w : Window) {N : ℕ} (sm : SmallSolution N) (g : Model.Gamma a.n) (ell : ℚ)
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g)
    (ok : WordBound a (Layout.payload a.B .root (rootData a.B g ell))) :
    protocol r sm a w (.root g ell) = (Call.mk .root g ell he hg ok).port w := by
  simp only [protocol,wireAt,wire,Call.port,Call.payload,Call.data,Call.levels,Request.levels,Layout.root_payload,root_counted]

theorem shift_port (w : Window) {N : ℕ} (sm : SmallSolution N) (g : Model.Gamma a.n) (ell : ℚ)
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g)
    (ok : WordBound a (Layout.payload a.B .shift (rootData a.B g ell))) :
    protocol r sm a w (.shift (rootData a.B g ell)) = (Call.mk .shift g ell he hg ok).port w := by
  simp only [protocol,wireAt,wire,Call.port,Call.payload,Call.data,Call.levels,Request.levels,Layout.shift_payload,shift_counted]

theorem width (j : Call r a) : Bounds.Inputs j.data (payloadBits a) := by
  have rootW : WordBound a (gammaWords j.g) := by
    intro z hz
    apply j.words
    unfold Layout.payload
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))
  exact Domain.inputs _ rootW (Domain.mesh_words j.scale j.reduced)

theorem returnWidth (j : Call r a) {w : Window} (ok : stdWidth a ≤ w.width) :
    ∀ z ∈ PublishPrefix.headWords j.mode j.data, bits z ≤ (w.env 0).width := by
  intro z hz
  have fit := (payload_fits_word a).trans (ok.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  change bits z ≤ _
  apply le_trans _ fit
  cases eq : j.mode with
  | shift => rw [eq] at hz; cases hz
  | root =>
    rw [eq] at hz
    change z ∈ (gammaWords j.g ++ wordsQ j.ell) ++ wordsQ (mesh a.B j.g.p j.ell) at hz
    rcases List.mem_append.mp hz with ge | md
    · apply j.words
      unfold Layout.payload
      apply List.mem_append_left
      rcases List.mem_append.mp ge with gamma | ell
      · exact List.mem_append_left _ (List.mem_append_right _ gamma)
      · exact List.mem_append_right _ ell
    · exact Domain.mesh_words j.scale j.reduced _ md

def base (j : Call r a) (w : Window) := Layout.scratch w a.B j.mode j.data
def arrays (j : Call r a) (w : Window) := Workspace.bases (j.base w) a.n

theorem space (j : Call r a) (w : Window) (h : sized w a j.levels j.payload) :
    Vectors.Room w a.n (j.arrays w) ∧
      w.ptr+2+(PublishPrefix.headWords j.mode j.data).length+2*a.n ≤ (j.arrays w).digits := by
  have large := Layout.room (by (unfold levels; cases j.mode <;> decide)) h
  have above := w.above
  have b : w.ptr+1 ≤ j.base w := by unfold base Layout.scratch; omega
  refine ⟨Workspace.room (by omega) large,?_⟩
  have ge : (gridWords j.data).length=6+a.n+2*a.n*a.n := by
    change ((PublishPrefix.copied j.data)++wordsQ j.data.delta).length=_
    simp [wordsQ,(SuccessFee.copied_length j.data)]; omega
  have original : w.ptr+3+2*a.n*a.n ≤ j.base w := by
    unfold base Layout.scratch Layout.payload
    have le : (wordsB a.B).length = 1+2*a.n*a.n := by
      change ((a.n:ℤ)::Gamma.InputSize.fractionWords a.B).length=_
      simp [Gamma.InputSize.fraction_length,Nat.add_comm]
    simp [le]; omega
  have extra : 1 ≤ a.n*a.n := a.valid.1.trans (Nat.le_mul_of_pos_right a.n a.valid.1)
  have count (j : Call r a) : Layout.gammaBase w a.n+2+a.n+2*a.n*a.n ≤ j.base w := by
    unfold base Layout.scratch Layout.payload Layout.gammaBase
    have g := SuccessFee.copied_length j.data
    simp only [PublishPrefix.copied,List.length_append,wordsQ,List.length_cons,List.length_nil] at g
    have wt : (wordsB a.B).length=1+2*a.n*a.n := by
      change ((a.n:ℤ)::Gamma.InputSize.fractionWords a.B).length=_
      simp [Gamma.InputSize.fraction_length,Nat.add_comm]
    simp [wt]; omega
  have extraRoom := count j
  unfold Layout.gammaBase at extraRoom
  change _ ≤ j.base w+4*(a.n*a.n)+2*a.n
  rw [Nat.mul_assoc 2 a.n a.n] at ge original extraRoom
  cases eq : j.mode <;> simp [PublishPrefix.headWords,ge] <;> omega

end Call
end LinftySVP.Layered.Main.Impl.Grid
