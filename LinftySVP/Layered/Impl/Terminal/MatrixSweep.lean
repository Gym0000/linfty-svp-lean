import LinftySVP.Layered.Impl.Terminal.MatrixTape

/-! Fill both n-by-n buffers by the two counters of the installed determinant
text. The written prefix grows in row-major order while the source is intact. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Kit Model
open private Machine.detEntry from LinftySVP.Layered.Impl.Terminal.Index

def rowHead : Ops := [.const 141 0,Machine.mov 142 6]
def rowBody := Machine.seqs [block rowHead,Machine.counted 142 Machine.detEntry,.atom (.add 140 140 Machine.one)]
def rowCells {w n} (l : Tape w n) (i : ℕ) := insert 142 (insert ctl (areaWrites l (i*n) n))
def sweepCells {w n} (l : Tape w n) := insert 147 (insert ctl (insert 140 (insert 142 (insert ctl (areaWrites l 0 (n*n))))))

private theorem area_address {w n} (l : Tape w n) (s len a : ℕ) (hi : a ≤ 257) (reg : a ∉ cellRegs) :
    a ∉ areaWrites l s len := by
  have low := l.low; have a := l.apartSrc; have f := l.apartAF
  simp [areaWrites,reg,Finset.mem_Ico]; omega

theorem columns {w n D sel pivot} {l : Tape w n} {v : Words w n D sel pivot} {m : Memory} (i : ℕ) (ri : i<n)
    (s : State l v (i*n) m) (row : m 140=i) (col : m 141=0) (cnt : m 142=n) :
    ∃ u k, Steps w (Machine.counted 142 Machine.detEntry) m u k ∧ k ≤ 23*n+3 ∧
      SameOutside (rowCells l i) m u ∧ State l v (i*n+n) u := by
  let I := fun j u => State l v (i*n+j) u ∧ u 140=(i : ℤ) ∧ u 141=(j : ℤ)
  have low := l.low; have ar := l.apartSrc; have sep := l.apartAF; have hi := l.top
  have nle := Nat.le_mul_of_pos_right n (show 0 < n by omega)
  have ctrl : ctl < w.hi := by change 256 < _; omega
  have stable (j : ℕ) (u : Memory) (a : ℕ) (x : ℤ) (where_ : a=(142 : Fin 256).val ∨ a=ctl)
      (h : I j u) : I j (u.update a x) := by
    rcases where_ with rfl|rfl
    all_goals exact ⟨h.1.update x (by decide) (by decide),by simpa [Finsupp.update_apply,show ctl=256 by rfl] using h.2.1,
      by simpa [Finsupp.update_apply,show ctl=256 by rfl] using h.2.2⟩
  have go (j : ℕ) (hj : j<n) (u : Memory) (h : I j u) (_ : u 142=((n-j : ℕ) : ℤ)) (_ : u 241=1) :
      ∃ t k, Steps w Machine.detEntry u t k ∧ k ≤ 19 ∧ SameOutside (areaWrites l (i*n) n) u t ∧ I (j+1) t := by
    obtain ⟨t,k,run,b,fr,next,c⟩ := next_cell i j ri hj h.2.1 h.2.2 h.1
    have sub : cellWrites (l.a+(i*n+j)) (l.f+(i*n+j)) ⊆ areaWrites l (i*n) n := by
      intro a ha; simp only [cellWrites,areaWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at ha ⊢
      rcases ha with hh|rfl|rfl <;> first | exact .inl hh | right; omega
    have all := fr.mono sub
    exact ⟨t,k,run,b,all,next,(all 140 (area_address _ _ _ _ (by decide) (by decide))).trans h.2.1,c⟩
  have init : I 0 m := ⟨by simpa only [Nat.add_zero] using s,row,col⟩
  obtain ⟨u,k,run,b,fr,out⟩ := counted_rows (r := 142) n 19 I ctrl (by omega) (by decide)
    (area_address _ _ _ _ (by decide) (by decide)) (area_address _ _ _ _ (by decide) (by decide)) stable go init cnt s.one
  exact ⟨u,k,run,b,fr,out.1⟩

private theorem single_row {w n D sel pivot} {l : Tape w n} {v : Words w n D sel pivot} {m : Memory}
    (i : ℕ) (ri : i<n) (s : State l v (i*n) m) (row : m 140=i) (zero : m 240=0) :
    ∃ u k, Steps w rowBody m u k ∧ k ≤ 23*n+6 ∧
      SameOutside (insert 140 (rowCells l i)) m u ∧ State l v ((i+1)*n) u ∧ u 140=((i+1 : ℕ) : ℤ) := by
  have low := l.low; have ar := l.apartSrc; have sep := l.apartAF; have hi := l.top
  have nle := Nat.le_mul_of_pos_right n (show 0<n by omega)
  have nw : addressBits n ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have iw : addressBits i ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have ow : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have begin : safeBlock w rowHead m := by
    simp [rowHead,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,s.dim,zero,nw,show bits 0=0 by rfl]; omega
  have writes : writesIn {141,142} rowHead m := by simp [writesIn,rowHead,Machine.mov,Named.Op.lower,bank,Op.writeAddress]
  let x := evalBlock rowHead m
  have f := evalBlock_frame writes
  have sx := s.keep (fun j hj => f j (Finset.disjoint_left.mp (by decide : Disjoint stateRegs ({141,142}:Finset ℕ)) hj))
    (fun j hj => f j (by simp; omega))
  have args : x 141=0 ∧ x 142=n := by simp [x,rowHead,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,s.dim,zero]
  obtain ⟨y,k,run,b,g,t⟩ := columns i ri sx ((f 140 (by decide)).trans row) args.1 args.2
  have yr : y 140=(i : ℤ) := (g 140 (by
    simp only [rowCells,Finset.mem_insert,not_or]; exact ⟨by decide,by decide,area_address _ _ _ _ (by decide) (by decide)⟩)).trans
    ((f 140 (by decide)).trans row)
  let u := y.update 140 ((i+1 : ℕ) : ℤ)
  have last : Steps w (.atom (.add 140 140 Machine.one)) y u 1 := by
    simpa [u,Named.Op.lower,bank,Op.eval,yr,t.one] using Steps.atom (w := w) (m := y) (.add (140 : Fin 256) 140 Machine.one)
      (by intro d h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,yr,t.one,iw,ow]; omega)
  have part := (Steps.block _ begin).seq (run.seq (last.seq (Steps.skip w u)))
  have sub : ({141,142}:Finset ℕ) ⊆ rowCells l i := by
    intro j h; rcases Finset.mem_insert.mp h with rfl|h
    · simp [rowCells,areaWrites,cellRegs]
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_insert_self ..
  refine ⟨u,_,part,by change 2+(k+(1+0)) ≤ _; omega,((f.mono sub).trans g |>.mono (Finset.subset_insert ..)).update (by simp) _,?_,by simp [u]⟩
  simpa only [Nat.add_mul,Nat.one_mul] using (t.update (i+1 : ℕ) (i := 140) (by decide) (by decide))

theorem sweep {w n D sel pivot} {l : Tape w n} {v : Words w n D sel pivot} {m : Memory}
    (s : State l v 0 m) (row : m 140=0) (count : m 147=n) (zero : m 240=0) :
    ∃ u k, Steps w (Machine.counted 147 rowBody) m u k ∧ k ≤ (23*n+10)*n+3 ∧
      SameOutside (sweepCells l) m u ∧ State l v (n*n) u := by
  let I := fun i u => State l v (i*n) u ∧ u 140=(i : ℤ) ∧ u 240=0
  let cells := insert 140 (insert 142 (insert ctl (areaWrites l 0 (n*n))))
  have low := l.low; have ar := l.apartSrc; have sep := l.apartAF; have hi := l.top
  have nle := Nat.le_mul_of_pos_right n ((Nat.zero_le pivot).trans_lt v.pivotFit)
  have safe (a : ℕ) (reg : a ∉ ({140,142,ctl} : Finset ℕ)) (small : a ≤ 257) (nc : a ∉ cellRegs) : a ∉ cells := by
    simp only [cells,Finset.mem_insert,Finset.mem_singleton,not_or] at reg ⊢
    exact ⟨reg.1,reg.2.1,reg.2.2,(area_address l 0 (n*n) a small nc)⟩
  have stable (i : ℕ) (u : Memory) (a : ℕ) (x : ℤ) (wh : a=(147 : Fin 256).val ∨ a=ctl)
      (h : I i u) : I i (u.update a x) := by
    rcases wh with rfl|rfl
    all_goals exact ⟨h.1.update x (by decide) (by decide),by simpa [Finsupp.update_apply,show ctl=256 by rfl] using h.2.1,
      by simpa [Finsupp.update_apply,show ctl=256 by rfl] using h.2.2⟩
  have go (i : ℕ) (ri : i<n) (u : Memory) (h : I i u) (_ : u 147=((n-i : ℕ) : ℤ)) (_ : u 241=1) :
      ∃ t k, Steps w rowBody u t k ∧ k ≤ 23*n+6 ∧ SameOutside cells u t ∧ I (i+1) t := by
    obtain ⟨t,k,run,b,fr,next,newRow⟩ := single_row i ri h.1 h.2.1 h.2.2
    have stop := Nat.mul_le_mul_right n (show i+1 ≤ n by omega)
    rw [Nat.add_mul,Nat.one_mul] at stop
    have sub : insert 140 (rowCells l i) ⊆ cells := by
      intro x hx
      simp only [rowCells,cells,areaWrites,Finset.mem_insert,Finset.mem_union,Finset.mem_Ico,Nat.add_zero] at hx ⊢
      rcases hx with h|h|h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))))
    have all := fr.mono sub
    exact ⟨t,k,run,b,all,next,newRow,(all 240 (safe 240 (by decide) (by decide) (by decide))).trans h.2.2⟩
  have init : I 0 m := ⟨by simpa using s,row,zero⟩
  obtain ⟨u,k,run,b,fr,out⟩ := counted_rows (r := 147) n (23*n+6) I (by change 256 < _; omega) (by omega) (by decide)
    (safe _ (by decide) (by decide) (by decide)) (safe _ (by decide) (by decide) (by decide)) stable go init count s.one
  exact ⟨u,k,run,b,fr,out.1⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
