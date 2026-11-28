import LinftySVP.Layered.Enumeration.Impl.Collect.AcceptSetup

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model
open Implementation (rationalInfNorm rationalInfNorm_cast)
open scoped Classical

theorem best_words (p : Prices) (a : Input) (b : Candidate a.B) (x : Vec a.n) :
    updateReply p a b x =
      (if x ∈ lattice a.B ∧ x ≠ 0 ∧ rationalInfNorm x < rationalInfNorm b.val
        then wordsV x else wordsV b.val) ++ p.handle a := by
  have comparison : rationalInfNorm x < rationalInfNorm b.val ↔ infNorm x < infNorm b.val := by
    rw [← rationalInfNorm_cast,← rationalInfNorm_cast,Rat.cast_lt]
  unfold updateReply
  rw [Main.Impl.Candidate.update_words_if]
  simp only [comparison]
  by_cases member : x ∈ lattice a.B <;> by_cases nonzero : x ≠ 0 <;>
    simp [member,nonzero]

end LinftySVP.Layered.Enumeration.Impl.Collect
