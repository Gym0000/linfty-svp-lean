import LinftySVP.Layered.Impl.Grid.Copy

/-! Root mode publishes the exact previously supplied Gamma and scale before
the two computed mesh words. The forward copy tolerates overlapping packet
positions. The cursor ends at the first output vector word. -/
namespace LinftySVP.Layered.Main.Impl.Grid.RootPrefix
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def start : Ops := [Machine.move 200 182,.add 201 184 177,.sub 201 201 182]
def finish : Ops := [.store 205 186,.add 205 205 176,.store 205 185,.add 205 205 176]
def writes (p n : ℕ) := Copy.regs ∪ Finset.Ico p (p+n+2)

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
local macro "root_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [Machine.move,safeBlock,safeOp,writesIn,
    evalBlock,Named.Op.lower,addr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,ite_eq_right,Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem emit {w : Window} {m : Memory} (p : ℕ) (q : ℚ) (lo : 256<p) (cap : p+2 ≤ w.hi)
    (ptr : m 205=p) (one : m 176=1) (num : m 186=q.num) (den : m 185=q.den)
    (wn : bits q.num ≤ (w.env 0).width) (wd : q.den.size ≤ (w.env 0).width) :
    let u := evalBlock finish m
    Steps w (block finish) m u 4 ∧ SameOutside ({205,p,p+1}:Finset ℕ) m u ∧
      Layout.Read u p (wordsQ q) ∧ u 205=(p+2:ℕ) := by
  have baseW : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have nextW : bits ((p:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth (by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have dw : addressBits q.den ≤ (w.env 0).width := wd
  have plus : ((p:ℤ)+1).toNat=p+1 := by omega
  have far (i : ℕ) (h : i ≤ 256) : i ≠ p := by omega
  have sep (i : ℕ) (h : i ≤ 256) : p ≠ i := by omega
  have far' (i : ℕ) (h : i ≤ 256) : i ≠ p+1 := by omega
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_,?_⟩
  · unfold finish; root_step
  · unfold finish; root_step
  · intro i hi
    change i<2 at hi
    interval_cases i <;> unfold finish wordsQ <;> root_step
  · unfold finish; push_cast; root_step

theorem run {w : Window} {m : Memory} (xs : List ℤ) (q : ℚ) (src dst ell : ℕ)
    (low : 256 < dst) (apart : dst ≤ src) (inputEnd : ell+2=src+xs.length)
    (cap : ell+2 ≤ w.hi) (room : dst+xs.length+2 ≤ w.hi) (data : Layout.Read m src xs)
    (source : m 182=src) (scale : m 184=ell) (cursor : m 205=dst)
    (zero : m 175=0) (one : m 176=1) (two : m 177=2)
    (mn : m 186=q.num) (md : m 185=q.den)
    (word : ∀ z ∈ xs++wordsQ q, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w Machine.copyGrid m u (8*xs.length+10) ∧ SameOutside (writes dst xs.length) m u ∧
      Layout.Read u dst (xs++wordsQ q) ∧ u 205=((dst+xs.length+2:ℕ):ℤ) := by
  have sw : addressBits src ≤ (w.env 0).width := addressWidth (by omega)
  have ew : addressBits ell ≤ (w.env 0).width := addressWidth (by omega)
  have tw : bits (2:ℤ) ≤ (w.env 0).width := addressWidth (show 2 ≤ w.hi by omega)
  have nextW : bits ((ell:ℤ)+2) ≤ (w.env 0).width := by
    rw [show (ell:ℤ)+2=((ell+2:ℕ):ℤ) by simp]; exact addressWidth cap
  let z := evalBlock start m
  have path : Steps w (block start) m z 3 := Steps.block _ (by unfold start; root_step)
  have f : SameOutside ({200,201}:Finset ℕ) m z := evalBlock_frame (ops := start) (by unfold start; root_step)
  have setup : z 200=src ∧ z 201=xs.length := by unfold z start; root_step
  have mid : Layout.Read z src xs := fun i hi => (f _ (by simp; omega)).trans (data i hi)
  obtain ⟨v,copy,fr,values,pos⟩ := Copy.run xs src dst z low apart (by omega) mid
    (fun x hx => word _ (List.mem_append_left _ hx)) setup.1 ((f 205 (by decide)).trans cursor)
    setup.2 ((f 176 (by decide)).trans one)
  have inc : ({200,201}:Finset ℕ) ⊆ Copy.writes dst xs.length :=
    (by decide : ({200,201}:Finset ℕ) ⊆ Copy.regs).trans Finset.subset_union_left
  have whole := (f.mono inc).trans fr
  have lowReg (i : ℕ) (h : i < 200) := whole i (by simp [Copy.writes,Copy.regs,show ctl=256 from rfl]; omega)
  have numW := word q.num (List.mem_append_right _ (by simp [wordsQ]))
  have denW := word (q.den:ℤ) (List.mem_append_right _ (by simp [wordsQ]))
  obtain ⟨put,ff,last,ptr⟩ := emit (dst+xs.length) q (by omega) room pos ((lowReg 176 (by decide)).trans one)
    ((lowReg 186 (by decide)).trans mn) ((lowReg 185 (by decide)).trans md) numW denW
  have sub : Copy.writes dst xs.length ⊆ writes dst xs.length :=
    Finset.union_subset_union_right (Finset.Ico_subset_Ico le_rfl (by omega))
  have tail : ({205,dst+xs.length,dst+xs.length+1}:Finset ℕ) ⊆ writes dst xs.length := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_union_left _ (by decide : 205 ∈ Copy.regs)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
      · obtain rfl := Finset.mem_singleton.mp hi
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  refine ⟨_,?_,(whole.mono sub).trans (ff.mono tail),?_,ptr⟩
  · rw [show 8*xs.length+10=3+(8*xs.length+3+(4+0)) by omega]
    exact path.seq (copy.seq (put.seq (Steps.skip _ _)))
  · intro i hi
    by_cases h : i<xs.length
    · rw [List.getElem_append_left h]
      exact (ff _ (by simp; omega)).trans (values i h)
    · have j : xs.length+(i-xs.length)=i := by omega
      rw [List.getElem_append_right (by omega : xs.length ≤ i)]
      have w := last (i-xs.length) (by (simp only [List.length_append] at hi; omega))
      rwa [Nat.add_assoc,j] at w

end LinftySVP.Layered.Main.Impl.Grid.RootPrefix
