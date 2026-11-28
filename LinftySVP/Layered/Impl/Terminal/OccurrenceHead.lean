import LinftySVP.Layered.Impl.Terminal.CoordinateNext
import LinftySVP.Layered.Impl.Terminal.SlotPrices

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Merge

def rowReads : List Load := [(111,35),(112,39),(128,37)]

theorem head_path {w : Window} {m : Memory} (s n px pz pc : ℕ) (spill : m 244=s) (zero : m 240=0) (ptr : m 131=px)
    (center : m (s+35)=pz) (coef : m (s+39)=pc) (dim : m (s+37)=n)
    (low : 257 < s) (room : s+39 < w.hi) (xb : px ≤ w.hi) (zb : pz ≤ w.hi) (cb : pc ≤ w.hi) (nb : n ≤ w.hi) :
    let v := evalBlock rowHead m
    Steps w (block rowHead) m v 13 ∧ SameOutside headBank m v ∧ v 128=(n : ℤ) ∧ Label.Cell px pz pc ⟨0,1⟩ 0 v := by
  have legal : ∀ e ∈ rowReads, e.1.val≠244 ∧ s+e.2 < w.hi ∧ bits (m (s+e.2)) ≤ (w.env 0).width := by
    intro e he; simp only [rowReads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> dsimp <;> refine ⟨by decide,by omega,?_⟩
    · exact center ▸ Rank.address_word w zb
    · exact coef ▸ Rank.address_word w cb
    · exact dim ▸ Rank.address_word w nb
  have valid : ∀ e ∈ rowReads, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e he; simp only [rowReads,List.mem_cons,List.not_mem_nil,or_false] at he; rcases he with rfl|rfl|rfl <;> decide
  obtain ⟨f,read⟩ := loaded rowReads m spill low valid (by decide)
  have first := loads_path (w := w) rowReads m spill low legal
  let t := evalBlock (loads rowReads) m
  let tr : List Words.Instruction := [.add 110 131 240 px 0,.lit 113 0,.lit 114 1,.lit 127 0]
  have base : t 131=(px : ℤ) := (f 131 (by decide)).trans ptr
  have null_ : t 240=0 := (f 240 (by decide)).trans zero
  have checked : Words.valid w {110,113,114,127} tr t := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,base,null_]; omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < w.hi; omega) checked
  change safeBlock w initAccum t at safe; change writesIn {110,113,114,127} initAccum t at fr; change evalBlock initAccum t=_ at eqn
  have g := evalBlock_frame fr
  have x₁ : t 111=pz := (read (111,35) (by decide)).trans center
  have x₂ : t 112=pc := (read (112,39) (by decide)).trans coef
  have x₃ : t 128=n := (read (128,37) (by decide)).trans dim
  rw [show rowHead=loads rowReads++initAccum by rfl,Merge.Signed.eval_append]
  refine ⟨Sequence.blocks _ _ first (Steps.block _ safe),(f.union_trans g).mono (by decide),(g 128 (by decide)).trans x₃,
    ⟨?_,(g 111 (by decide)).trans x₁,(g 112 (by decide)).trans x₂,?_,?_,?_⟩⟩
  all_goals change evalBlock initAccum t _=_; rw [eqn]; simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
