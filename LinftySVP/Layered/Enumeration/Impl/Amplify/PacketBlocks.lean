import LinftySVP.Layered.Enumeration.Impl.Amplify.CallFrame
import LinftySVP.Layered.Impl.Merge.Words

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge

theorem childHeader_path {W : Window} {m : Memory} {c len : ℕ} (above : 257 < c)
    (room : c+len+1 ≤ W.hi) (cp : m 7 = c) (br : m 1 = 257)
    (one : m 13 = 1) (cnt : m 21 = len) :
    let u := evalBlock childHeader m
    Steps W (block childHeader) m u 4 ∧ SameOutside ({24,257,c} : Finset ℕ) m u ∧
      u c = len ∧ u 257 = (c+len+1 : ℕ) := by
  let trace : List Words.Instruction :=
    [.store 7 21 c len, .add 24 7 21 c len, .add 24 24 13 (c+len) 1, .store 1 24 257 (c+len+1)]
  have n7 : 7 ≠ c := by omega
  have n21 : 21 ≠ c := by omega
  have n13 : 13 ≠ c := by omega
  have n1 : 1 ≠ c := by omega
  have n24 : c ≠ 24 := by omega
  have n257 : c ≠ 257 := by omega
  have good : Words.valid W {24,257,c} trace m := by
    simp [trace,Words.valid,Words.Instruction.legal,Words.Instruction.dest,
      Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,cp,br,one,cnt,n7,n21,n13,n1]
    omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock childHeader m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [eqn]
  simp [trace,Words.replay,Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,
    Finsupp.update_apply,n24,n257]

end LinftySVP.Layered.Enumeration.Impl.Amplify
