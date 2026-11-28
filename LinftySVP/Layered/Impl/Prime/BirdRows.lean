import LinftySVP.Layered.Impl.Prime.BirdEntry

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
open Algorithm Structured Model Kit

private def colTail (g n i j : ℕ) := entryRegs ∪ Finset.Ico (g+(i*n+j)) (g+(i+1)*n)
private def rowTail (g n i : ℕ) := rowRegs ∪ Finset.Ico (g+i*n) (g+n*n)
private def colInit : Ops := [.const 71 0,.add 74 6 5]
private def rowNext : Ops := [.add 70 70 3,.sub 73 73 3]
def rowBody : Text := sequence [block colInit,.whilePos 74 entry,block rowNext]
def rows : Text := .whilePos 73 rowBody

def entryCount (n i : ℕ) := 4+(19*(n-(i+1))+3)+10
def rowMax (n : ℕ) := n*(19*n+20)+7

private theorem addrWord {w : Window} (n : ℕ) (bound : n ≤ w.hi) : bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le bound).trans (by simp [Window.env]; omega)

private theorem cols {w n A F U M} {l : Layout w n} (s : Width l A F U M) (i j : ℕ) (m : Memory)
    (st : Data l A F m) (hi : i < n) (hj : j ≤ n)
    (ri : m 70 = i) (cj : m 71 = j) (left : m 74 = ((n-j : ℕ) : ℤ)) :
    ∃ u, Steps w (.whilePos 74 entry) m u ((n-j)*(entryCount n i+3)+3) ∧
      SameOutside (colTail l.g n i j) m u ∧ ∀ k, j ≤ k → k < n → u (l.g+(i*n+k)) = nextValue n A F i k := by
  have low := l.lowG; have cap := l.capG
  have limit : (i+1)*n = i*n+n := by rw [Nat.add_mul,Nat.one_mul]
  have rowEnd := Nat.mul_le_mul_right n (show i+1 ≤ n by omega)
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
  have room : ctl < w.hi := by change 256 < _; omega
  induction rem : n-j generalizing j m with
  | zero =>
    have x : m 74 = 0 := by rw [left,rem]; rfl
    have run := Steps.whileDone (w := w) (r := (74:Reg)) (body := entry) (by change ¬0 < m 74; omega)
      room (x ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
    refine ⟨_,by simpa using run,(SameOutside.refl _ m).update (a := ctl)
      (Finset.mem_union_left _ (by decide : ctl ∈ entryRegs)) 1,?_⟩
    intro k hk lt; omega
  | succ rem ih =>
    obtain ⟨v,step,frame,cNext,leftNext,found⟩ := entry_path s i j m st hi (by omega) ri cj left
    let z := v.update ctl 1
    let dest := l.g+(i*n+j)
    have keep : SameOutside (entryRegs ∪ {dest}) m z :=
      frame.update (Finset.mem_union_left _ (by decide : ctl ∈ entryRegs)) 1
    have sub : entryRegs ∪ {dest} ⊆ rowRegs ∪ cellRange l.g (n*n) := by
      apply Finset.union_subset_union (by decide : entryRegs ⊆ rowRegs)
      exact Finset.singleton_subset_iff.mpr (in_matrix hi (by omega))
    have static : z 70 = i := (keep _ (by simp [dest,entryRegs,innerRegs]; omega)).trans ri
    obtain ⟨u,rest,fr,stored⟩ := ih (j+1) z (st.keep (keep.mono sub)) (by omega) static
      (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using cNext)
      (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using leftNext) (by omega)
    have run := Steps.whileMore (r := (74:Reg)) (m := m) (by change 0 < m 74; omega) room
      (left ▸ addrWord (w := w) (n-j) (by omega)) step rest
    have here : entryRegs ∪ {dest} ⊆ colTail l.g n i j := Finset.union_subset_union (by rfl)
      (Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨le_rfl,by dsimp [dest]; omega⟩))
    have grow : colTail l.g n i (j+1) ⊆ colTail l.g n i j :=
      Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico (by omega) le_rfl)
    refine ⟨u,?_,(keep.mono here).trans (fr.mono grow),?_⟩
    · convert run using 1; rw [Nat.succ_mul]; unfold entryCount; omega
    · intro k hk hkn
      by_cases eqn : k=j
      · subst k
        have disj : dest ∉ colTail l.g n i (j+1) := by simp [colTail,dest,entryRegs,innerRegs]; omega
        have ne : l.g+(i*n+j) ≠ 256 := by omega
        exact (fr _ disj).trans (by simpa [dest,z,show ctl = 256 from rfl,Finsupp.update_apply,ne] using found)
      · exact stored k (by omega) hkn

private theorem one_row {w n A F U M} {l : Layout w n} (s : Width l A F U M) (i : ℕ) (m : Memory)
    (st : Data l A F m) (hi : i < n) (ri : m 70 = i) (left : m 73 = ((n-i : ℕ) : ℤ)) :
    ∃ u k, Steps w rowBody m u k ∧ k ≤ rowMax n ∧
      SameOutside (rowRegs ∪ Finset.Ico (l.g+i*n) (l.g+(i+1)*n)) m u ∧
      u 70 = ((i+1 : ℕ) : ℤ) ∧ u 73 = ((n-(i+1) : ℕ) : ℤ) ∧
      ∀ j < n, u (l.g+(i*n+j)) = nextValue n A F i j := by
  have low := l.lowG; have cap := l.capG
  have room : 256 < w.hi := by omega
  have nn : n ≤ w.hi := (Nat.le_mul_of_pos_right n (by omega : 0 < n)).trans (by omega)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := addrWord (w := w) 1 (by omega)
  have wn : addressBits n ≤ _ := addrWord (w := w) n nn
  have wi : addressBits i ≤ _ := addrWord (w := w) i (by omega)
  have wl : bits ((n : ℤ)-i) ≤ (w.env 0).width := by rw [← Nat.cast_sub hi.le]; exact addrWord _ (by omega)
  let x := evalBlock colInit m
  have head := Steps.block (w := w) (m := m) colInit (by
    simp [colInit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,st.dim,st.zero,w0,wn]; omega)
  have keep : SameOutside ({71,74}:Finset ℕ) m x :=
    evalBlock_frame (ops := colInit) (by simp [colInit,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have sd := st.keep ((keep.mono (by decide)).mono (Finset.subset_union_left ..))
  obtain ⟨v,body,fr,stored⟩ := cols s i 0 x sd hi (Nat.zero_le _) ((keep _ (by decide)).trans ri)
    (by dsimp [x]; simp [colInit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
    (by dsimp [x]; simp [colInit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,st.dim,st.zero])
  have carry (j : ℕ) (small : j ≤ 257) (away : j ∉ entryRegs) (apart : j ∉ ({71,74}:Finset ℕ)) : v j = m j := by
    apply (fr _ ?_).trans (keep j apart)
    simp only [colTail,Finset.mem_union,Finset.mem_Ico,not_or]; exact ⟨away,by omega⟩
  have row := (carry 70 (by decide) (by decide) (by decide)).trans ri
  have leftV := (carry 73 (by decide) (by decide) (by decide)).trans left
  have one := (carry 3 (by decide) (by decide) (by decide)).trans st.one
  let u := evalBlock rowNext v
  have endRun := Steps.block (w := w) (m := v) rowNext (by
    simp [rowNext,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,row,leftV,one,w1,wi,wl,Nat.cast_sub hi.le]; omega)
  have endFrame : SameOutside ({70,73}:Finset ℕ) v u :=
    evalBlock_frame (ops := rowNext) (by simp [rowNext,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have sub : colTail l.g n i 0 ⊆ rowRegs ∪ Finset.Ico (l.g+i*n) (l.g+(i+1)*n) := by
    simpa only [colTail,Nat.add_zero] using (Finset.union_subset_union (by decide : entryRegs ⊆ rowRegs) (Finset.Subset.refl _))
  have b : entryCount n i+3 ≤ 19*n+20 := by unfold entryCount; omega
  refine ⟨u,_,head.seq (body.seq (endRun.seq (Steps.skip w u))),?_,
    (((keep.mono (by decide)).mono (Finset.subset_union_left ..)).trans (fr.mono sub)).trans
      ((endFrame.mono (by decide : ({70,73}:Finset ℕ) ⊆ rowRegs)).mono (Finset.subset_union_left ..)),?_,?_,?_⟩
  · change 2+((n-0)*(entryCount n i+3)+3+(2+0)) ≤ n*(19*n+20)+7
    rw [Nat.sub_zero]; have := Nat.mul_le_mul_left n b; omega
  · simp [u,rowNext,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,row,one]
  · simp [u,rowNext,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,leftV,one,Nat.cast_sub hi.le]; omega
  · intro j hj; exact (endFrame _ (by simp; omega)).trans (stored j (Nat.zero_le _) hj)

theorem rows_path {w n A F U M} {l : Layout w n} (s : Width l A F U M) (i : ℕ) (m : Memory)
    (st : Data l A F m) (hi : i ≤ n) (row : m 70 = i) (left : m 73 = ((n-i : ℕ) : ℤ)) :
    ∃ u k, Steps w rows m u k ∧ k ≤ (n-i)*(rowMax n+3)+3 ∧ SameOutside (rowTail l.g n i) m u ∧
      ∀ k, i ≤ k → k < n → ∀ j < n, u (l.g+(k*n+j)) = nextValue n A F k j := by
  have low := l.lowG; have cap := l.capG
  have room : ctl < w.hi := by change 256 < _; omega
  induction rem : n-i generalizing i m with
  | zero =>
    have z : m 73 = 0 := by rw [left,rem]; rfl
    have run := Steps.whileDone (w := w) (r := (73:Reg)) (body := rowBody) (m := m)
      (by change ¬0 < m 73; omega) room (z ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
    exact ⟨_,3,run,by simp,(SameOutside.refl _ m).update (a := ctl) (Finset.mem_union_left _ (by decide : ctl ∈ rowRegs)) 1,
      fun k h1 h2 => by omega⟩
  | succ rem ih =>
    have nn : n ≤ n*n := Nat.le_mul_of_pos_right n (by omega)
    have endRow := Nat.mul_le_mul_right n (show i+1 ≤ n by omega)
    have advance : (i+1)*n = i*n+n := by rw [Nat.add_mul,Nat.one_mul]
    obtain ⟨v,j,body,count,fr,ri,rc,writes⟩ := one_row s i m st (by omega) row left
    let z := v.update ctl 1
    have keep : SameOutside (rowRegs ∪ Finset.Ico (l.g+i*n) (l.g+(i+1)*n)) m z :=
      fr.update (Finset.mem_union_left _ (by decide : ctl ∈ rowRegs)) 1
    have sub : rowRegs ∪ Finset.Ico (l.g+i*n) (l.g+(i+1)*n) ⊆ rowTail l.g n i :=
      Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico le_rfl (by omega))
    have owned : rowTail l.g n i ⊆ rowRegs ∪ cellRange l.g (n*n) :=
      Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico (by omega) le_rfl)
    obtain ⟨u,k,rest,bk,fu,stored⟩ := ih (i+1) z (st.keep ((keep.mono sub).mono owned)) (by omega)
      (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using ri)
      (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using rc) (by omega)
    have run := Steps.whileMore (r := (73:Reg)) (m := m) (by change 0 < m 73; omega)
      room (left ▸ addrWord (w := w) (n-i) (by omega)) body rest
    have grow : rowTail l.g n (i+1) ⊆ rowTail l.g n i :=
      Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico (by omega) le_rfl)
    refine ⟨u,_,run,by rw [Nat.succ_mul]; omega,(keep.mono sub).trans (fu.mono grow),?_⟩
    intro ii hf iiN jj hJ
    by_cases e : ii=i
    · subst ii
      have pos : l.g+(i*n+jj) ≠ 256 := by omega
      have disj : l.g+(i*n+jj) ∉ rowTail l.g n (i+1) := by simp [rowTail,rowRegs,innerRegs]; omega
      exact (fu _ disj).trans (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply,pos] using writes jj hJ)
    · exact stored ii (by omega) iiN jj hJ

end LinftySVP.Layered.Main.Impl.Prime.Prepare.Bird
