import LinftySVP.Layered.Impl.Build.RowDot
import LinftySVP.Layered.Impl.Build.RhsLoop
import LinftySVP.Layered.Impl.Build.WriteCoordinate

/-! Write each normalized coordinate while keeping the matrix pointer advanced
by one row. Register 189 supplies n after Bézout has used register 40. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Merge.Signed
open scoped Matrix BigOperators
open private Controller.finishCoordinate from LinftySVP.Layered.Impl.Build.RightWire
open private Candidate.IntegerPreimage.counted Candidate.Path Candidate.matrix_index from LinftySVP.Layered.Impl.Candidate

def rowWrites (p n : ℕ) := Finset.Ico 20 43 ∪ {256} ∪ Finset.Ico 185 203 ∪ Finset.Ico p (p+2*n)
def rowCount (n K : ℕ) := 10*n+38+30*K.size

def rowValue {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (y b : Fin n → ℤ) (i : Fin n) :=
  y i+C.mulVec b i

structure RowBounds {n : ℕ} (w : Window) (C : Matrix (Fin n) (Fin n) ℤ) (y b : Fin n → ℤ) (K : ℕ) : Prop where
  matrix : ∀ i j, bits (C i j) ≤ (w.env 0).width
  rhs : ∀ i, bits (y i) ≤ (w.env 0).width
  mask : ∀ j, bits (b j) ≤ (w.env 0).width
  term : ∀ i j, bits (C i j*b j) ≤ (w.env 0).width
  sums : ∀ i j, j < n → bits (partialSum (y i) (C i) b j) ≤ (w.env 0).width
  total : ∀ i, (rowValue C y b i).natAbs ≤ K

private theorem initialize_row {w : Window} {m : Memory} (p q n : ℕ) (y : ℤ) (lo : 257 ≤ p)
    (ph : p < w.hi) (qh : q ≤ w.hi) (nh : n ≤ w.hi) (ptr : m 195 = p) (mask : m 48 = q)
    (dim : m 189 = n) (zero : m 149 = 0) (input : m p = y) (wy : bits y ≤ (w.env 0).width) :
    ∃ u, Steps w (block [.load 201 195,Controller.copy 196 48,Controller.copy 198 189]) m u 3 ∧
      SameOutside ({201,196,198} : Finset ℕ) m u ∧ u 201 = y ∧ u 196 = q ∧ u 198 = n := by
  let tr : List Line := [.load 201 195 p y,.add 196 48 149 q 0,.add 198 189 149 n 0]
  have qw : addressBits q ≤ (w.env 0).width := Merge.Rank.address_word w qh
  have nw : addressBits n ≤ (w.env 0).width := Merge.Rank.address_word w nh
  have ok : SignedTrace.check w {201,196,198} tr (PageTrace.initial m) := by
    simp [tr,SignedTrace.check,SignedTrace.legal,SignedTrace.advance,SignedTrace.destReg,Line.add,Line.dest,
      PageTrace.initial,ptr,mask,dim,zero,input,wy,qw,nw,show bits (0:ℤ)=0 from rfl]; omega
  obtain ⟨run,fr,out⟩ := SignedTrace.run (by change 256 < _; omega) ok
  have qr : (evalBlock (tr.map Line.op) m) 196 = (q:ℤ)+0 := out.1 196
  have nr : (evalBlock (tr.map Line.op) m) 198 = (n:ℤ)+0 := out.1 198
  rw [add_zero] at qr nr
  exact ⟨_,run,fr,out.1 201,qr,nr⟩

private structure InRow {n : ℕ} (a b v p D : ℕ) (C : Matrix (Fin n) (Fin n) ℤ)
    (y mask : Fin n → ℤ) (result : Vec n) (i : ℕ) (m : Memory) : Prop where
  aPtr : m 194 = (a+i*n : ℕ)
  bPtr : m 195 = (b+i : ℕ)
  flags : m 48 = v
  dest : m 185 = (p+2*i : ℕ)
  count : m 197 = (n-i : ℕ)
  dim : m 189 = n
  den : m 186 = D
  zero : m 149 = 0
  one : m 150 = 1
  matrix : ∀ l j : Fin n, m (a+l.val*n+j.val) = C l j
  rhs : ∀ l : Fin n, m (b+l.val) = y l
  bitsAt : ∀ l : Fin n, m (v+l.val) = mask l
  before : ∀ l : Fin n, l.val < i → m (p+2*l.val) = (result l).num ∧ m (p+2*l.val+1) = (result l).den

private theorem coordinate_item {w : Window} {m : Memory} {n a b v p D K j : ℕ}
    {C : Matrix (Fin n) (Fin n) ℤ} {y mask : Fin n → ℤ} {result : Vec n} (lt : j < n) (Dpos : 0 < D)
    (lo : 257 < p) (apart : p+2*n ≤ a ∧ p+2*n ≤ b ∧ p+2*n ≤ v)
    (cap : a+n*n ≤ w.hi ∧ b+n ≤ w.hi ∧ v+n ≤ w.hi)
    (width : RowBounds w C y mask K) (dB : D ≤ K) (fits : K.size ≤ (w.env 0).width)
    (eqn : ∀ i, Rat.normalize (rowValue C y mask i) D Dpos.ne' = result i)
    (s : InRow a b v p D C y mask result j m) :
    Candidate.Path w (rowWrites p n) Controller.finishCoordinate m (rowCount n K)
      (InRow a b v p D C y mask result (j+1)) := by
  let i : Fin n := ⟨j,lt⟩
  have rowEnd : (j+1)*n ≤ n*n := Nat.mul_le_mul_right _ lt
  rw [Nat.add_mul,Nat.one_mul] at rowEnd
  obtain ⟨u,init,fu,value,flags,count⟩ := initialize_row (w := w) (b+j) v n (y i) (by omega)
    (by omega) (by omega) (by omega) s.bPtr s.flags s.dim s.zero (s.rhs i) (width.rhs i)
  have read (r : ℕ) (h : 257 ≤ r) := fu r (by simp; omega)
  obtain ⟨z,k,sum,hk,fz,total,next⟩ := sum_loop (w := w) (a+j*n) v (y i) (C i) mask
    (by omega) (by omega) (by omega) cap.2.2 ((fu 194 (by decide)).trans s.aPtr) flags count
    ((fu 150 (by decide)).trans s.one) value (fun l => (read _ (by omega)).trans (s.matrix i l))
    (fun l => (read _ (by omega)).trans (s.bitsAt l)) (width.matrix i) width.mask (width.term i) (width.sums i)
  have zr (r : ℕ) (h : r ∈ ({48,149,150,185,186,189,195,197} : Finset ℕ)) : z r = m r := by
    apply (fz r ?_).trans (fu r ?_)
    all_goals simp only [sumWrites,Finset.mem_insert,Finset.mem_singleton] at h ⊢; omega
  have cnt : z 197 = ((n-(j+1)+1 : ℕ) : ℤ) := by rw [zr 197 (by decide),s.count]; omega
  obtain ⟨last,l,write,paid,fl,num,den,dest,rhs,remaining,dim⟩ :=
    Controller.write_coordinate_path (w := w) (rowValue C y mask i) D K (p+2*j) (b+j) (n-(j+1)) Dpos total
      ((zr 186 (by decide)).trans s.den) ((zr 149 (by decide)).trans s.zero) ((zr 150 (by decide)).trans s.one)
      ((zr 185 (by decide)).trans s.dest) ((zr 195 (by decide)).trans s.bPtr) cnt (by omega) (by omega)
      (by omega) (by omega) (width.total i) dB fits
  have subset : Controller.coordinateWrites (p+2*j) ⊆ rowWrites p n := by
    intro r h
    simp only [Controller.coordinateWrites,Gamma.Arithmetic.normalizationWrites,ReduceBasis.Bezout.writes,rowWrites,
      show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,Finset.mem_Ico] at h ⊢; omega
  have same : SameOutside (rowWrites p n) m last := (fu.mono (by
    intro r h; simp [rowWrites] at h ⊢; omega)).trans ((fz.mono (by intro r h; simp [sumWrites,rowWrites] at h ⊢; omega)).trans (fl.mono subset))
  have keep (r : ℕ) (high : p+2*n ≤ r) := same r (by simp [rowWrites]; omega)
  have earlier (r : ℕ) (low : p ≤ r) (hi : r < p+2*j) : last r = m r :=
    (fl r (by simp [Controller.coordinateWrites,Gamma.Arithmetic.normalizationWrites,ReduceBasis.Bezout.writes,
      show ctl=256 from rfl]; omega)).trans ((fz r (by simp [sumWrites]; omega)).trans (read r (by omega)))
  have preserve (r : ℕ) (h : r ∈ ({48,149,150,186,194} : Finset ℕ)) : last r = z r := by
    apply fl
    simp only [Controller.coordinateWrites,Gamma.Arithmetic.normalizationWrites,ReduceBasis.Bezout.writes,
      show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] at h ⊢; omega
  have size := Nat.size_le_size (width.total i)
  rw [eqn] at num den
  refine ⟨last,_,init.seq (sum.seq (write.seq (Steps.skip _ _))),by unfold rowCount; omega,same,
    ⟨?_,?_,(preserve 48 (by decide)).trans ((zr 48 (by decide)).trans s.flags),?_,remaining,
      dim.trans ((zr 189 (by decide)).trans s.dim),(preserve 186 (by decide)).trans ((zr 186 (by decide)).trans s.den),
      (preserve 149 (by decide)).trans ((zr 149 (by decide)).trans s.zero),
      (preserve 150 (by decide)).trans ((zr 150 (by decide)).trans s.one),
      fun l t => (keep _ (by omega)).trans (s.matrix l t),fun l => (keep _ (by omega)).trans (s.rhs l),
      fun l => (keep _ (by omega)).trans (s.bitsAt l),?_⟩⟩
  · simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using (preserve 194 (by decide)).trans next
  · simpa only [Nat.add_assoc] using rhs
  · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using dest
  · intro t ht
    by_cases e : t.val = j
    · obtain rfl : t = i := Fin.ext e; exact ⟨num,den⟩
    · exact ⟨(earlier _ (by omega) (by omega)).trans (s.before t (by omega)).1,
        (earlier _ (by omega) (by omega)).trans (s.before t (by omega)).2⟩

theorem coordinates_loop {w : Window} {m : Memory} {n : ℕ} (a b v p D K : ℕ)
    (C : Matrix (Fin n) (Fin n) ℤ) (y mask : Fin n → ℤ) (result : Vec n) (Dpos : 0 < D)
    (lo : 257 < p) (apart : p+2*n ≤ a ∧ p+2*n ≤ b ∧ p+2*n ≤ v)
    (cap : a+n*n ≤ w.hi ∧ b+n ≤ w.hi ∧ v+n ≤ w.hi)
    (width : RowBounds w C y mask K) (dB : D ≤ K) (fits : K.size ≤ (w.env 0).width)
    (eqn : ∀ i, Rat.normalize (rowValue C y mask i) D Dpos.ne' = result i)
    (ra : m 194 = a) (rb : m 195 = b) (flags : m 48 = v) (dest : m 185 = p) (cnt : m 197 = n)
    (dim : m 189 = n) (den : m 186 = D) (zero : m 149 = 0) (one : m 150 = 1)
    (matrix : ∀ l j : Fin n, m (a+l.val*n+j.val) = C l j)
    (rhs : ∀ l : Fin n, m (b+l.val) = y l) (bitsAt : ∀ l : Fin n, m (v+l.val) = mask l) :
    ∃ u j, Steps w (.whilePos 197 Controller.finishCoordinate) m u j ∧ j ≤ n*(rowCount n K+3)+3 ∧
      SameOutside (rowWrites p n) m u ∧ Coords u p result := by
  have start : InRow a b v p D C y mask result 0 m :=
    ⟨by simpa using ra,by simpa using rb,flags,by simpa using dest,by simpa using cnt,dim,den,zero,one,matrix,rhs,bitsAt,
      by intro i hi; omega⟩
  have move (j : ℕ) (_ : j ≤ n) (u : Memory) (s : InRow a b v p D C y mask result j u) :
      InRow a b v p D C y mask result j (u.update ctl 1) := by
    have keep (r : ℕ) (ne : r ≠ 256) : (u.update ctl 1) r = u r := by simp [Finsupp.update_apply,show ctl=256 from rfl,ne]
    refine ⟨(keep _ (by decide)).trans s.aPtr,(keep _ (by decide)).trans s.bPtr,(keep _ (by decide)).trans s.flags,
      (keep _ (by decide)).trans s.dest,(keep _ (by decide)).trans s.count,(keep _ (by decide)).trans s.dim,
      (keep _ (by decide)).trans s.den,(keep _ (by decide)).trans s.zero,(keep _ (by decide)).trans s.one,
      fun l j => (keep _ (by omega)).trans (s.matrix l j),fun l => (keep _ (by omega)).trans (s.rhs l),
      fun l => (keep _ (by omega)).trans (s.bitsAt l),fun l h => ⟨(keep _ (by omega)).trans (s.before l h).1,
      (keep _ (by omega)).trans (s.before l h).2⟩⟩
  obtain ⟨u,j,run,paid,fr,out⟩ := Candidate.IntegerPreimage.counted (r := 197) (w := w)
    (by change 256 < _; omega) (show ctl ∈ rowWrites p n by simp [rowWrites,show ctl=256 from rfl])
    (show n ≤ w.hi by omega) (InRow a b v p D C y mask result) (fun _ _ _ s => s.count) move
    (fun _ lt _ s => coordinate_item lt Dpos lo apart cap width dB fits eqn s) 0 (Nat.zero_le _) m start
  exact ⟨u,j,run,by simpa only [Nat.sub_zero] using paid,fr,fun l => out.before l l.isLt⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
