import LinftySVP.Layered.Impl.Terminal.Difference

/-! The full vector walk. Each selected left/right row remains intact, and
the report buffer contains the exact canonical numerator/denominator pairs. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Difference
open Algorithm Structured Model Kit ReduceBasis

def atRow (p i : ℕ) := p+2*i

def VectorAt {n : ℕ} (m : Memory) (p : ℕ) (x : Vec n) :=
  ∀ i : Fin n, Rational.Pair m (atRow p i.val) (x i)

private theorem keepPair {m t : Memory} {p : ℕ} {x : ℚ} (pair : Rational.Pair m p x)
    (a : t p = m p) (b : t (p+1) = m (p+1)) : Rational.Pair t p x :=
  ⟨a.trans pair.num,b.trans pair.den⟩

private structure Inv {n : ℕ} (x y : Vec n) (p q dst k : ℕ) (m : Memory) : Prop where
  atIndex : ∃ j, j+k=n ∧ Cursor m (atRow p j) (atRow q j) (atRow dst j) k ∧
    ∀ i : Fin n, i.val < j → Rational.Pair m (atRow dst i.val) ((x-y) i)
  lhs : VectorAt m p x
  rhs : VectorAt m q y

theorem vector_path {w : Window} {m : Memory} {n p q dst b : ℕ} (x y : Vec n)
    (lo : 257 < p ∧ 257 < q) (apart : p+2*n ≤ dst ∧ q+2*n ≤ dst) (room : dst+2*n ≤ w.hi)
    (cur : Cursor m p q dst n) (rx : VectorAt m p x) (ry : VectorAt m q y)
    (wx : ∀ i, Rational.Width (x i) b) (wy : ∀ i, Rational.Width (y i) b)
    (word : 2*b+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ (84+60*b)*n+3 ∧
      SameOutside (writes dst n) m u ∧ VectorAt u dst (x-y) := by
  have ctlIn : ctl ∈ writes dst n := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have stable {k : ℕ} {v : Memory} (st : Inv x y p q dst k v) : Inv x y p q dst k (v.update ctl 1) := by
    obtain ⟨⟨j,total,c,pref⟩,xx,yy⟩ := st
    have stay (i : ℕ) (ne : i ≠ 256) : (v.update ctl 1) i = v i := by
      simp [Finsupp.update_apply,show ctl = 256 by rfl,ne]
    have keep {a : ℕ} (h : 256 < a) {z : ℚ} (d : Rational.Pair v a z) :=
      keepPair d (stay _ (by omega)) (stay _ (by omega))
    refine ⟨⟨j,total,?_,fun i hi => keep (by unfold atRow; omega) (pref i hi)⟩,
      fun i => keep (by unfold atRow; omega) (xx i),fun i => keep (by unfold atRow; omega) (yy i)⟩
    exact ⟨(stay 100 (by decide)).trans c.x,(stay 101 (by decide)).trans c.y,
      (stay 102 (by decide)).trans c.target,(stay 103 (by decide)).trans c.count,
      (stay 104 (by decide)).trans c.one,(stay 106 (by decide)).trans c.two⟩
  have step {k : ℕ} {v : Memory} (st : Inv x y p q dst (k+1) v) :
      ∃ t j, Steps w body v t j ∧ j ≤ 81+60*b ∧ SameOutside (writes dst n) v t ∧ Inv x y p q dst k t := by
    obtain ⟨⟨j,total,c,pref⟩,xx,yy⟩ := st
    let i : Fin n := ⟨j,by omega⟩
    obtain ⟨t,steps,path,cost,frame,out,next⟩ := cell_path (x := x i) (y := y i) c (xx i) (yy i)
      (by unfold atRow; omega) (by unfold atRow; omega) (wx i) (wy i) word
    have keep (a : ℕ) (h : 256 < a) (before : a < atRow dst j) : t a = v a :=
      frame _ (Finset.notMem_union.mpr ⟨scratch_high h,fun inside => (Nat.not_le_of_lt before)
        (Finset.mem_Ico.mp inside).1⟩)
    have keepAt {a : ℕ} {z : ℚ} (h : 256 < a) (before : a+1 < atRow dst j)
        (pair : Rational.Pair v a z) : Rational.Pair t a z :=
      keepPair pair (keep _ h (by omega)) (keep _ (by omega) before)
    have sub : writes (atRow dst j) 1 ⊆ writes dst n := by
      apply Finset.union_subset_union_right
      intro x hx
      simp only [Finset.mem_Ico,atRow] at *
      omega
    refine ⟨t,steps,path,cost,frame.mono sub,⟨⟨j+1,by omega,?_,?_⟩,?_,?_⟩⟩
    · simpa only [atRow,Nat.mul_succ,← Nat.add_assoc] using next
    · intro l hl
      by_cases eql : l.val = j
      · have e : l = i := Fin.ext eql
        subst l
        exact out
      · exact keepAt (by unfold atRow; omega) (by unfold atRow; omega) (pref l (by omega))
    · intro l
      exact keepAt (by unfold atRow; omega) (by unfold atRow; omega) (xx l)
    · intro l
      exact keepAt (by unfold atRow; omega) (by unfold atRow; omega) (yy l)
  have init : Inv x y p q dst n m := ⟨⟨0,by omega,by simpa [atRow] using cur,by intros; omega⟩,rx,ry⟩
  have guard {k v} (h : Inv x y p q dst k v) : v 103 = (k : ℤ) := h.atIndex.choose_spec.2.1.count
  have guardWord {k v} (h : Inv x y p q dst k v) : bits (v 103) ≤ (w.env 0).width := by
    rw [guard h]
    apply addressWidth
    obtain ⟨j,total,_⟩ := h.atIndex
    omega
  obtain ⟨u,k,path,cost,frame,final⟩ := countDown (counter := (103 : Fin 256)) (Inv x y p q dst) (81+60*b)
    (by (change 256 < w.hi; omega)) ctlIn guard guardWord stable step init
  obtain ⟨j,total,_,out⟩ := final.atIndex
  exact ⟨u,k,path,by simpa only [show 81+60*b+3 = 84+60*b by omega] using cost,frame,
    fun i => out i (by have := i.isLt; omega)⟩

theorem words_of_vector {n p : ℕ} {m : Memory} {x : Vec n} (data : VectorAt m p x) :
    Packet.Stored m p (wordsV x) := by
  induction n generalizing p with
  | zero => simp [wordsV,Packet.Stored]
  | succ n ih =>
    let y : Vec n := fun i => x i.succ
    have tail : VectorAt m (p+2) y := fun i => by
      simpa [atRow,Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,y]
        using data i.succ
    have parts : wordsV x = (x 0).num :: ((x 0).den : ℤ) :: wordsV y := by
      rw [wordsV,List.ofFn_succ,List.flatten_cons]; rfl
    rw [parts]
    intro i hi
    cases i with
    | zero => simpa [atRow] using (data 0).num
    | succ i =>
      cases i with
      | zero => simpa [atRow] using (data 0).den
      | succ i =>
        have ix : i < (wordsV y).length := by simpa using hi
        change m (p+(i+1+1)) = (wordsV y)[i]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (ih tail) i ix

end LinftySVP.Layered.Main.Impl.Terminal.Difference
