import LinftySVP.Layered.Impl.Terminal.CandidateNormalize

/-! The physical proposal and incumbent themselves give a comparison and
integer-kernel word envelope for C2 termination. The window's addresses and
the frozen packet stay fixed. No assumption on report widths is used. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit Candidate Candidate.IntegerPreimage
open Implementation.MatrixParsing (matrixValues)
open private Ratio Ratio.small Ratio.ofRat Ratio.num Ratio.den updateWords word_vec_rat seed_words
  matrixValue_bits commonDen adjWidth cleared_magnitude integralMatrix integralRhs magnitude cleared from LinftySVP.Layered.Impl.Candidate

def wordBound (a : Input) (b : Candidate a.B) (v : Vec a.n) :=
  max (payloadBits a) ((updateWords a b v).map bits).sum
def denBound (a : Input) (v : Vec a.n) := (commonDen a v).size
def coefficientBound (a : Input) (b : Candidate a.B) (v : Vec a.n) := wordBound a b v+denBound a v
def kernelWidth (n T : ℕ) := 2*((n+2)*adjWidth (2*T+n) n)+n+1
def padded (a : Input) (b : Candidate a.B) (v : Vec a.n) (w : Window) : Window :=
  let T := wordBound a b v
  let C := coefficientBound a b v
  {w with width := max w.width (max (4*T+1) (max (C+1) (kernelWidth a.n C)))}

theorem widths (a : Input) (b : Candidate a.B) (v : Vec a.n) (w : Window) :
    let W := ((padded a b v w).env 0).width
    4*wordBound a b v+1 ≤ W ∧ coefficientBound a b v+1 ≤ W ∧ kernelWidth a.n (coefficientBound a b v) ≤ W := by
  dsimp [padded,Window.env]; omega

theorem words (a : Input) (b : Candidate a.B) (v : Vec a.n) {z : ℤ} (hz : z ∈ updateWords a b v) :
    bits z ≤ wordBound a b v := (List.le_sum_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩)).trans (le_max_right ..)

private theorem mono {T U : ℕ} {q : Ratio} (h : Ratio.small T q) (le : T≤U) : Ratio.small U q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) le),h.2.trans (Nat.pow_le_pow_right (by decide) le)⟩

theorem mat_small (a : Input) (b : Candidate a.B) (v : Vec a.n) (q : ℚ) (hq : q ∈ matrixValues a.B) :
    Ratio.small (wordBound a b v) (Ratio.ofRat q) := mono (matrixValue_bits a q hq) (le_max_left ..)

theorem vec_small (a : Input) (b : Candidate a.B) (v : Vec a.n) (q : ℚ) (hq : q ∈ List.ofFn v) :
    Ratio.small (wordBound a b v) (Ratio.ofRat q) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact word_vec_rat v (fun _ h => words a b v (List.mem_append_right _ h)) i

theorem denominator_le (a : Input) (v : Vec a.n) : commonDen a v ≤ 2^denBound a v := (Nat.lt_size_self _).le

theorem integer_bounds (a : Input) (b : Candidate a.B) (v : Vec a.n) :
    magnitude (integralMatrix a v) (coefficientBound a b v) ∧
      ∀ i, ((integralRhs a v) i).natAbs ≤ 2^coefficientBound a b v := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · exact cleared_magnitude (a.B i j) (denominator_le a v) (mono (seed_words a i j) (le_max_left ..))
  · exact cleared_magnitude (v i) (denominator_le a v) (vec_small a b v _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem packet_padded {a : Input} {b : Candidate a.B} {v : Vec a.n} {w : Window} {xs : List ℤ} {m : Memory}
    (h : PacketData w xs m) : PacketData (padded a b v w) xs m := ⟨h.base,h.brkReg,h.top,h.brk,h.room,h.head,h.word⟩

theorem sized_padded {a : Input} {b : Candidate a.B} {v : Vec a.n} {w : Window} {xs : List ℤ} {level : ℕ}
    (h : sized w a level xs) : sized (padded a b v w) a level xs := ⟨h.1,h.2.trans (le_max_left ..)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
