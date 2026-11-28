import LinftySVP.Layered.Impl.Build.Rhs

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit
open private Candidate.IntegerPreimage.counted Candidate.Path Candidate.vector_coordinates
  from LinftySVP.Layered.Impl.Candidate

abbrev Coords {n : ℕ} (m : Memory) (p : ℕ) (v : Vec n) :=
  ∀ i : Fin n, m (p+2*i.val) = (v i).num ∧ m (p+2*i.val+1) = (v i).den

theorem coordsOfStored {n : ℕ} {p : ℕ} {m : Memory} (v : Vec n) (read : Stored m p (wordsV v)) :
    Coords m p v := by
  intro i
  have h := Candidate.vector_coordinates v read i.val (by simpa only [List.length_ofFn] using i.isLt)
  simpa only [Nat.mul_comm i.val 2,List.getElem_ofFn,Fin.eta] using h

private structure RowState {n : ℕ} (p q o D : ℕ) (a b : Vec n) (j : ℕ) (m : Memory) : Prop where
  regs : RhsRegs (p+2*j) (q+2*j) (o+j) (n-j) D m
  lhs : Coords m p a
  rhs : Coords m q b
  out : ∀ i : Fin n, i.val < j → m (o+i.val) = difference D (a i) (b i)

private theorem rhs_body {w : Window} {n p q o j D : ℕ} {a b : Vec n} {m : Memory} (lt : j < n)
    (lp : 257 ≤ p) (lq : 257 ≤ q) (lo : 257 ≤ o) (ap : p+2*n ≤ o) (bp : q+2*n ≤ o)
    (cap : o+n ≤ w.hi) (wa : ∀ i, PairBound w D (a i)) (wb : ∀ i, PairBound w D (b i))
    (width : bits (D : ℤ) ≤ (w.env 0).width) (diff : ∀ i, bits (difference D (a i) (b i)) ≤ (w.env 0).width)
    (st : RowState p q o D a b j m) :
    Candidate.Path w (rhsCells o n) rhsCode m 16 (RowState p q o D a b (j+1)) := by
  let i : Fin n := ⟨j,lt⟩
  let k := n-(j+1)
  have eqn : n-j = k+1 := by dsimp [k]; omega
  have regs : RhsRegs (p+2*j) (q+2*j) (o+j) (k+1) D m := eqn ▸ st.regs
  obtain ⟨u,run,fr,next,saved⟩ := rhs_item (w := w) _ _ _ _ D (a i) (b i) regs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (st.lhs i).1 (st.lhs i).2 (st.rhs i).1 (st.rhs i).2 (wa i) (wb i) width (diff i)
  have keep (h : ℕ) (lower : 257 ≤ h) (distinct : h ≠ o+j) := fr h (by simp; omega)
  have coords {src : ℕ} {v : Vec n} (h : Coords m src v) (low : 257 ≤ src) (endAt : src+2*n ≤ o) : Coords u src v := by
    intro t
    have := t.isLt
    exact ⟨(keep _ (by omega) (by omega)).trans (h t).1,(keep _ (by omega) (by omega)).trans (h t).2⟩
  refine ⟨u,16,run,le_rfl,fr.mono ?_,⟨?_,coords st.lhs lp ap,coords st.rhs lq bp,?_⟩⟩
  · intro t ht; simp [rhsCells] at ht ⊢; omega
  · simpa only [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,k] using next
  · intro t ht
    by_cases same : t.val = j
    · have e : t = i := Fin.ext same
      subst t; exact saved
    · exact (keep _ (by omega) (by omega)).trans (st.out t (by omega))

/-- The n-row loop writes the cleared integer RHS in order, using 19n+3
actual instructions including all loop tests and back transfers. -/
theorem rhs_loop {w : Window} {m : Memory} {n : ℕ} (p q o D : ℕ) (a b : Vec n)
    (lp : 257 ≤ p) (lq : 257 ≤ q) (lo : 257 ≤ o) (ap : p+2*n ≤ o) (bp : q+2*n ≤ o)
    (cap : o+n ≤ w.hi) (reg : RhsRegs p q o n D m) (aa : Coords m p a) (bb : Coords m q b)
    (wa : ∀ i, PairBound w D (a i)) (wb : ∀ i, PairBound w D (b i)) (width : bits (D : ℤ) ≤ (w.env 0).width)
    (diff : ∀ i, bits (difference D (a i) (b i)) ≤ (w.env 0).width) :
    ∃ u j, Steps w (.whilePos 197 rhsCode) m u j ∧ j ≤ n*19+3 ∧ SameOutside (rhsCells o n) m u ∧
      ∀ i : Fin n, u (o+i.val) = difference D (a i) (b i) := by
  have init : RowState p q o D a b 0 m := ⟨by simpa using reg,aa,bb,by intro i hi; omega⟩
  have transfer (j : ℕ) (_ : j ≤ n) (u : Memory) (s : RowState p q o D a b j u) :
      RowState p q o D a b j (u.update ctl 1) := by
    have ne (r : ℕ) (h : r ≠ 256) : (u.update ctl 1) r = u r := by
      simp [Finsupp.update_apply,show ctl=256 from rfl,h]
    refine ⟨⟨(ne 194 (by decide)).trans s.regs.lhs,(ne 195 (by decide)).trans s.regs.rhs,
      (ne 196 (by decide)).trans s.regs.out,(ne 197 (by decide)).trans s.regs.count,
      (ne 186 (by decide)).trans s.regs.denom,(ne 150 (by decide)).trans s.regs.one,
      (ne 153 (by decide)).trans s.regs.two⟩,fun i => ⟨(ne _ (by omega)).trans (s.lhs i).1,
      (ne _ (by omega)).trans (s.lhs i).2⟩,fun i => ⟨(ne _ (by omega)).trans (s.rhs i).1,
      (ne _ (by omega)).trans (s.rhs i).2⟩,fun i hi => (ne _ (by omega)).trans (s.out i hi)⟩
  obtain ⟨u,j,loop,paid,fr,endRow⟩ := Candidate.IntegerPreimage.counted (r := 197) (w := w)
    (show ctl < w.hi by change 256 < _; omega) (show ctl ∈ rhsCells o n by simp [rhsCells,show ctl=256 from rfl])
    (show n ≤ w.hi by omega) (RowState p q o D a b) (fun _ _ _ s => s.regs.count) transfer
    (fun j hj u h => rhs_body hj lp lq lo ap bp cap wa wb width diff h) 0 (Nat.zero_le _) m init
  exact ⟨u,j,loop,by simpa only [Nat.sub_zero] using paid,fr,fun i => endRow.out i i.isLt⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
