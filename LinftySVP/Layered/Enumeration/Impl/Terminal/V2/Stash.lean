import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Budget
import LinftySVP.Layered.Enumeration.Impl.Terminal.Headers

/-! # Reading the descriptor stash at register 2 -/

namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge
open Main.Impl.Terminal.Packet (Stored)

theorem fetch_regs {e : Window} {m : Memory} {base : ℕ}
    (lo : 257 < base) (hi : base ≤ e.hi) (top : m 2 = (base : ℤ)) :
    let u := evalBlock fetchOps m
    Steps e (block fetchOps) m u 3 ∧ SameOutside ({229,230,231} : Finset ℕ) m u ∧
      u 231 = (base : ℤ) ∧ u 229 = 1 := by
  let ls : List Words.Instruction := [.lit 229 1, .lit 230 0, .add 231 2 230 base 0]
  have ok : Words.valid e ({229,230,231} : Finset ℕ) ls m := by
    simp [ls,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,top]; omega
  obtain ⟨sf,wr,eqn⟩ := Words.trace (by change 256 < e.hi; omega) ok
  change safeBlock e fetchOps m at sf; change writesIn _ fetchOps m at wr
  change evalBlock fetchOps m = _ at eqn
  refine ⟨Steps.block _ sf,evalBlock_frame wr,?_,?_⟩ <;> rw [eqn] <;>
    simp [ls,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply]

theorem fetch_path {p : Prices} {a : Input} {base : ℕ} {m : Memory}
    (lo : 257 < base) (hi : base+6 ≤ (p.window a).hi) (top : m 2 = (base : ℤ))
    (data : Stored m base (p.handle a)) :
    ∃ u, Steps (p.window a) fetchStash m u 15 ∧
      SameOutside (Finset.Ico 229 238) m u ∧ Stored u 232 (p.handle a) := by
  obtain ⟨beg,f,ptr,stride⟩ := fetch_regs (e := p.window a) lo (by omega) top
  have words : Stored _ base (p.handle a) := fun i h =>
    (f _ (by simp; omega)).trans (data i h)
  obtain ⟨u,read,rf,out⟩ := read_handle_path lo hi ptr stride words
  refine ⟨u,beg.seq read,(f.union_trans rf).mono ?_,out⟩
  intro i hi
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢
  omega

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
