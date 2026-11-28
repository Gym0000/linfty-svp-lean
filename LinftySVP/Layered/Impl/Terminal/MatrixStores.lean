import LinftySVP.Layered.Impl.Terminal.MatrixChoice

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Model Kit Prime.Prepare
open private Machine.detEntry from LinftySVP.Layered.Impl.Terminal.Index

def cellRegs : Finset ℕ := {141,143,144,145} ∪ selectRegs
def cellWrites (A F : ℕ) := cellRegs ∪ {A,F}

structure Pointers (p A F col : ℕ) (m : Memory) : Prop where
  source : m 143=p
  first : m 144=A
  second : m 145=F
  column : m 141=col

private theorem advance {w : Window} {m : Memory} {p A F col : ℕ} {v : ℤ}
    (c : Pointers p A F col m) (one : m 241=1) (two : m 242=2) (word : m 148=v)
    (lo : 257 < p) (sep : p < A) (apart : A < F) (room : F < w.hi) (colFit : col ≤ w.hi)
    (width : bits v ≤ (w.env 0).width) :
    let u := evalBlock advanceOps m
    Steps w (block advanceOps) m u 6 ∧ SameOutside (cellWrites A F) m u ∧
      u A=v ∧ u F=v ∧ Pointers (p+2) (A+1) (F+1) (col+1) u := by
  obtain ⟨ptr,aa,ff,cc⟩ := c
  let tr : List Merge.Signed.Line := [.store 144 148 A v,.store 145 148 F v,
    .add 144 144 241 A 1,.add 145 145 241 F 1,.add 143 143 242 p 2,.add 141 141 241 col 1]
  have aw : addressBits A ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have fw : addressBits F ≤ (w.env 0).width := Merge.Rank.address_word w room.le
  have pw : addressBits p ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have cw : addressBits col ≤ (w.env 0).width := Merge.Rank.address_word w colFit
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have tw : bits (2 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 2 ≤ w.hi)
  have ra (i : ℕ) (h : i ≤ 256) : i ≠ A := by omega
  have rf (i : ℕ) (h : i ≤ 256) : i ≠ F := by omega
  have ar (i : ℕ) (h : i ≤ 256) : A ≠ i := (ra i h).symm
  have rr (i : ℕ) (h : i ≤ 256) : F ≠ i := (rf i h).symm
  have ok : Merge.Signed.valid w (cellWrites A F) tr m := by
    simp (disch := omega) [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.put,
      Merge.Signed.Line.dest,Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,
      cellWrites,cellRegs,selectRegs,ptr,aa,ff,cc,one,two,word,ra,rf,ar,rr,apart.ne,apart.ne'] <;>
      (repeat' apply And.intro) <;> first | omega | assumption
  obtain ⟨safe,fr,eqn⟩ := Merge.Signed.trace (by omega : 256 < w.hi) ok
  change safeBlock w advanceOps m at safe
  change writesIn (cellWrites A F) advanceOps m at fr
  change evalBlock advanceOps m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_,?_,?_⟩ <;> rw [eqn]
  all_goals first | constructor | skip
  all_goals simp (disch := omega) [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,
    Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,ra,rf,ar,rr,apart.ne,apart.ne'] <;> omega

theorem cell_path {w : Window} {m : Memory} {D sel pivot row col p A F n : ℕ} {q : ℚ}
    (src : Source m D sel pivot row col p q) (ptrs : Pointers p A F col m) (two : m 242=2)
    (ri : row < n) (ci : col < n) (pi : pivot < n) (si : sel ≤ n)
    (lo : 257 < p) (sep : p+1 < A) (apart : A < F) (room : F < w.hi) (space : n*n ≤ w.hi)
    (dw : bits (D : ℤ) ≤ (w.env 0).width) (nw : bits q.num ≤ (w.env 0).width)
    (qw : bits (q.den : ℤ) ≤ (w.env 0).width) (sw : bits (scaled D q) ≤ (w.env 0).width) :
    let val := value D sel pivot row col q
    ∃ u k, Steps w Machine.detEntry m u k ∧ k ≤ 19 ∧ SameOutside (cellWrites A F) m u ∧
      u A=val ∧ u F=val ∧ Pointers (p+2) (A+1) (F+1) (col+1) u := by
  intro val
  have nle := (Nat.le_mul_of_pos_right n (show 0<n by omega)).trans space
  obtain ⟨v,k,select,b,fr,out⟩ := select_path src ri ci pi si lo (by omega) space dw nw qw
  have ptr : Pointers p A F col v := ⟨(fr 143 (by decide)).trans ptrs.source,
    (fr 144 (by decide)).trans ptrs.first,(fr 145 (by decide)).trans ptrs.second,(fr 141 (by decide)).trans ptrs.column⟩
  have vw : bits val ≤ (w.env 0).width := by
    dsimp [val,value]; split
    · exact sw
    · split
      · exact Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
      · exact Nat.zero_le _
  obtain ⟨path,keep,aa,ff,cur⟩ := advance ptr ((fr 241 (by decide)).trans src.one)
    ((fr 242 (by decide)).trans two) out lo (by omega) apart room (by omega) vw
  rw [entry_text]
  exact ⟨_,_,select.seq path,by omega,
    (fr.mono (Finset.subset_union_right.trans Finset.subset_union_left)).trans keep,aa,ff,cur⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
