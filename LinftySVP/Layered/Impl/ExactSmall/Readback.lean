import LinftySVP.Layered.Impl.ExactSmall.Normalize
import LinftySVP.Layered.Impl.ExactSmall.ScoringLaw

/-! Final traversal of the winner. The output grows below the integer
matrix, so every later row is available unchanged when its turn comes. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Readback
open Algorithm Structured Kit Model
open ReduceBasis (addressWidth)

def pointWord {n} (R q D : ℕ) (f : Fin n → ℤ) := mkRat (rowSum (2*R+1) R (List.ofFn f) q) D
def output {n} (R q D : ℕ) (rows : List (Fin n → ℤ)) := rows.flatMap fun f => wordsQ (pointWord R q D f)

theorem output_sample {n} {A : C5.Mat n n} {H D} (table : Scaled A H D) (pos : 0 < D)
    (c : C14.Code n) : output (C14.radius n) c.val D (List.ofFn H) = wordsV (C14.sample A c).point := by
  have val (i : Fin n) : pointWord (C14.radius n) c.val D (H i) = (C14.sample A c).point i := by
    rw [pointWord,Rat.mkRat_eq_div]
    apply (div_eq_iff (Nat.cast_pos.mpr pos : 0 < (D : ℚ)).ne').mpr
    simpa only [C14.radix,mul_comm (D : ℚ)] using rowSum_scaled table c i
  simp [output,wordsV,List.flatMap_def,List.map_ofFn,Function.comp_def,val]

def body : Text := .seq (block Score.startRow) (.seq Row.code (.seq Normalize.code (block Score.nextRow)))
def code : Text := .whilePos 71 body
def regs : Finset ℕ := Row.writes ∪ Normalize.regs ∪ {71}
def writes (p k : ℕ) : Finset ℕ := regs ∪ Finset.Ico p (p+2*k)

theorem high {p : ℕ} (lo : 256 < p) : p ∉ regs := by
  simp [regs,Row.writes,Normalize.regs,ReduceBasis.Bezout.writes,show ctl = 256 from rfl]; omega

private theorem regKeep {p k i : ℕ} (lo : 257 < p) (low : i ≤ 256) (away : i ∉ regs) :
    i ∉ writes p k := by simp [writes,away]; omega

private theorem keepInputs {m v : Memory} {p k n R q} (h : SameOutside (writes p k) m v) (lo : 257 < p)
    (regsIn : Score.Inputs m n R q) : Score.Inputs v n R q :=
  ⟨(h 63 (regKeep lo (by decide) (by decide))).trans regsIn.base,
    (h 64 (regKeep lo (by decide) (by decide))).trans regsIn.radius,
    (h 66 (regKeep lo (by decide) (by decide))).trans regsIn.one,
    (h 69 (regKeep lo (by decide) (by decide))).trans regsIn.dim,
    (h 70 (regKeep lo (by decide) (by decide))).trans regsIn.trial,
    (h 74 (regKeep lo (by decide) (by decide))).trans regsIn.zero⟩

private theorem oneRow {w : Window} {m : Memory} {n p out q D R K left : ℕ} (f : Fin n → ℤ)
    (st : Score.Inputs m n R q) (ptr : m 60 = p) (dest : m 83 = out) (den : m 85 = D)
    (leftReg : m 71 = (left+1 : ℕ)) (data : Cells m p (List.ofFn f)) (lo : 257 < out)
    (apart : out+2 ≤ p) (hi : p+n ≤ w.hi) (cr : left+1 ≤ w.hi) (rp : 0 < R) (dp : 0 < D) (dw : D ≤ K)
    (qw : q.size ≤ (w.env 0).width) (bw : (2*R+1).size ≤ (w.env 0).width)
    (kw : K.size ≤ (w.env 0).width) (bound : R*mass (List.ofFn f) ≤ K) :
    ∃ u k, Steps w body m u k ∧ k ≤ 11*n+37+30*K.size ∧ SameOutside (writes out 1) m u ∧
      u 60 = (p+n : ℕ) ∧ u 83 = (out+2 : ℕ) ∧ u 71 = (left : ℤ) ∧
      u out = (pointWord R q D f).num ∧ u (out+1) = ((pointWord R q D f).den : ℤ) := by
  have room : 256 < w.hi := by omega
  obtain ⟨start,sw,init⟩ := Score.start_run ptr st room (addressWidth (show n ≤ w.hi by omega)) qw
  have data' : Cells (evalBlock Score.startRow m) p (List.ofFn f) := by
    intro j hj; exact (sw _ (by simp; omega)).trans (data j hj)
  obtain ⟨v,row,rwrt,pointer,value⟩ := Row.run (List.ofFn f) p q R K 0 (by simpa using init) data'
    (by omega) (by simpa using hi) rp qw bw kw (by simpa using bound)
  simp only [List.length_ofFn,zero_add] at row pointer value
  have rd (i : ℕ) (h : i ∉ Row.writes) (h' : i ∉ ({61,62,65} : Finset ℕ)) :
      v i = m i := (rwrt i h).trans (sw i h')
  have bx := (rowSum_abs R q (List.ofFn f)).trans bound
  obtain ⟨t,i,norm,ic,nw,num,denom,next⟩ := Normalize.run out D K _ ((rd 83 (by decide) (by decide)).trans dest)
    value ((rd 85 (by decide) (by decide)).trans den) ((rd 74 (by decide) (by decide)).trans st.zero)
    ((rd 66 (by decide) (by decide)).trans st.one) lo (by omega) dp dw bx kw
  have nr (i : ℕ) (h : i ∉ Normalize.regs) (hi : i ≤ 256) : i ∉ Normalize.writes out := by
    simp [Normalize.writes,h]; omega
  have p' := (nw 60 (nr 60 (by decide) (by decide))).trans pointer
  have l' := (nw 71 (nr 71 (by decide) (by decide))).trans ((rd 71 (by decide) (by decide)).trans leftReg)
  have o' := (nw 66 (nr 66 (by decide) (by decide))).trans ((rd 66 (by decide) (by decide)).trans st.one)
  obtain ⟨advance,aw,cnt⟩ := Score.advance_run l' o' room cr
  have includeRegs : regs ⊆ writes out 1 := Finset.subset_union_left
  have includeNorm : Normalize.writes out ⊆ writes out 1 := by
    intro j hj; simp only [Normalize.writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with inside|rfl|rfl
    · exact includeRegs (Finset.mem_union_left _ (Finset.mem_union_right _ inside))
    all_goals apply Finset.mem_union_right; simp
  have bxw := Nat.size_le_size bx
  refine ⟨_,_,start.seq (row.seq (norm.seq advance)),by omega,
    (sw.mono (Finset.Subset.trans (show {61,62,65} ⊆ regs by decide) includeRegs)).trans
      ((rwrt.mono (Finset.Subset.trans (show Row.writes ⊆ regs by decide) includeRegs)).trans
      ((nw.mono includeNorm).trans (aw.mono (Finset.Subset.trans (show {71} ⊆ regs by decide) includeRegs)))),
    (aw 60 (by decide)).trans p',(aw 83 (by decide)).trans next,cnt,
    (aw out (by simp; omega)).trans num,(aw (out+1) (by simp; omega)).trans denom⟩

/-- Each returned word is established on the final memory, including
words written before the last row and before the final control transfer. -/
theorem run {w : Window} {m : Memory} {n p out q D R K : ℕ} (rows : List (Fin n → ℤ))
    (st : Score.Inputs m n R q) (ptr : m 60 = p) (dest : m 83 = out) (den : m 85 = D)
    (lr : m 71 = rows.length) (data : Cells m p (rowWords rows)) (lo : 257 < out)
    (apart : out+2*rows.length ≤ p) (hi : p+rows.length*n ≤ w.hi) (cr : rows.length ≤ w.hi)
    (rp : 0 < R) (dp : 0 < D) (dw : D ≤ K) (qw : q.size ≤ (w.env 0).width)
    (bw : (2*R+1).size ≤ (w.env 0).width) (kw : K.size ≤ (w.env 0).width)
    (bounds : ∀ f ∈ rows, R*mass (List.ofFn f) ≤ K) :
    ∃ u k, Steps w code m u k ∧ k ≤ (11*n+40+30*K.size)*rows.length+3 ∧
      SameOutside (writes out rows.length) m u ∧ Cells u out (output R q D rows) := by
  induction rows generalizing m p out with
  | nil =>
    have off : ¬0 < m 71 := by simp [lr]
    refine ⟨_,_,Steps.whileDone (r := (71 : Fin 256)) off (by change 256 < _; omega) (lr ▸ Nat.zero_le _),by simp,
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide : ctl ∈ regs)) 1,?_⟩
    intro j hj; simp [output] at hj
  | cons f fs ih =>
    simp only [List.length_cons,Nat.succ_mul,Nat.mul_succ] at hi lr apart cr
    have firstData : Cells m p (List.ofFn f) := by
      intro j hj; exact (data j (show j < (List.ofFn f ++ rowWords fs).length by simp only [List.length_append]; omega)).trans
        (List.getElem_append_left hj)
    obtain ⟨v,i,step,ic,frame,ptr',out',left,num,denom⟩ := oneRow f st ptr dest den lr firstData lo
      (by omega) (by omega) cr rp dp dw qw bw kw (bounds f (by simp))
    let z := v.update ctl 1
    have keep : SameOutside (writes out 1) m z := frame.update (Finset.mem_union_left _ (by decide : ctl ∈ regs)) 1
    have reg (j : ℕ) (h : j < 256) : z j = v j := by simp [z,Finsupp.update_apply,show ctl = 256 from rfl,h.ne]
    have outside {j : ℕ} (h : out+2 ≤ j) : j ∉ writes out 1 := by
      simp [writes,high (show 256 < j by omega)]; omega
    have tailData : Cells z (p+n) (rowWords fs) := by
      intro j hj
      have stored := data (n+j) (by simpa [rowWords] using hj)
      rw [keep _ (outside (by omega)),show p+n+j = p+(n+j) by omega,stored]
      change (List.ofFn f ++ rowWords fs)[n+j]'(by simpa using hj) = _
      rw [List.getElem_append_right (by simp)]
      apply getElem_congr_idx; simp
    obtain ⟨u,j,rest,jc,f2,tail⟩ := ih (keepInputs keep lo st) ((reg 60 (by decide)).trans ptr')
      ((reg 83 (by decide)).trans out') ((keep 85 (regKeep lo (by decide) (by decide))).trans den)
      ((reg 71 (by decide)).trans left) tailData (by omega) (by omega) (by omega) (by omega)
      (fun g hg => bounds g (by simp [hg]))
    have on : 0 < m 71 := by rw [lr]; positivity
    refine ⟨_,_,Steps.whileMore (r := (71 : Fin 256)) on (by change 256 < _; omega) (lr ▸ addressWidth cr) step rest,
      by rw [List.length_cons,Nat.mul_succ]; omega,?_,?_⟩
    · apply (keep.mono ?_).trans (f2.mono ?_) <;> intro j hj
      all_goals simp only [writes,Finset.mem_union,Finset.mem_Ico,List.length_cons,Nat.mul_succ] at hj ⊢
      all_goals rcases hj with mem|inRange
      all_goals first | exact Or.inl mem | exact Or.inr (by omega)
    · have earlier (j : ℕ) (hj : j < 2) : u (out+j) = v (out+j) := by
        have highJ : 256 < out+j := by omega
        rw [f2 _ (by simp [writes,high highJ]; omega)]
        simp [z,Finsupp.update_apply,show ctl = 256 from rfl,(Nat.ne_of_gt highJ)]
      intro l hl
      change l < (wordsQ (pointWord R q D f) ++ output R q D fs).length at hl
      change u (out+l) = (wordsQ (pointWord R q D f) ++ output R q D fs)[l]
      have size : (wordsQ (pointWord R q D f)).length = 2 := rfl
      by_cases h : l < 2
      · rw [earlier l h,List.getElem_append_left (size ▸ h)]
        interval_cases l <;> simp [wordsQ,num,denom]
      · rw [List.getElem_append_right (show (wordsQ (pointWord R q D f)).length ≤ l by omega)]
        have loc : out+l = out+2+(l-2) := by omega
        rw [loc]
        exact tail (l-2) (by simp only [List.length_append,size] at hl; omega)

end LinftySVP.Layered.Main.Impl.ExactSmall.Readback
