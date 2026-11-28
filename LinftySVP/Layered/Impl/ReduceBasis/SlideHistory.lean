import LinftySVP.Layered.Impl.ReduceBasis.SlideOracle
import LinftySVP.Layered.Impl.ReduceBasis.LLLContract

/-! Exact query selection and input-only capacity for a caller-owned query
history below the opaque oracle's scratch. Discarding a candidate in a tour
does not discard the queries used to produce it. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHistory
open C5
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def record (o : Oracle) {m d} (B : Mat m d) : Query := ⟨m,d,B,(o B).out,(o B).work⟩

@[simp] theorem bind_calls {α β} (r : Run α) (f : α → Run β) :
    (r >>= f).calls=r.calls++(f r.out).calls := rfl
@[simp] theorem pure_calls {α} (a : α) : (pure a : Run α).calls=[] := rfl

@[simp] theorem tidy_calls {m d} (B : Mat m d) (U : Change d) : (tidy B U).calls=[] := rfl
@[simp] theorem install_calls {m d} (B : Mat m d) (z : Coeff d) : (C5.install B z).calls=[] := by
  simp only [C5.install,bind_calls,tidy_calls,LLL.calls_nil,arithmetic,C5.ArithmeticProof.matRead,List.nil_append,List.append_nil]
@[simp] theorem primal_calls (o : Oracle) {m d} (B : Mat m d) :
    (primal o B).calls=[record o B] := by simp [primal,query,record]
@[simp] theorem dualMove_calls (o : Oracle) {m d} (B : Mat m d) :
    (dualMove o B).calls=[record o (reverseDual B)] := by
  simp only [dualMove,bind_calls,arithmetic,C5.ArithmeticProof.matRead,tidy_calls,LLL.calls_nil,primal_calls,
    List.nil_append,List.append_nil]
def selected {m d} (B : Mat m d) (U : Change d) (start len : ℕ) (dualBlock : Bool) : Mat m len :=
  let A := C5.block (applyChange B U) start len
  if dualBlock then reverseDual A else A

theorem moveAt_calls (o : Oracle) {m d} (B : Mat m d) (U : Change d) (start len : ℕ) (dualBlock : Bool) :
    (moveAt o B U start len dualBlock).calls=[record o (selected B U start len dualBlock)] := by
  cases dualBlock <;> simp only [moveAt,bind_calls,C5.ArithmeticProof.matRead,arithmetic,tidy_calls,selected,
    Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,primal_calls,dualMove_calls,List.nil_append,List.append_nil]

structure Fits (m maxRank slots : ℕ) (qs : List Query) : Prop where
  count : qs.length≤ slots
  shape : ∀ q∈qs, q.rows=m ∧ q.rank≤ maxRank

theorem Fits.mono {m r c qs r' c'} (f : Fits m r c qs) (rank : r≤r') (cap : c≤c') : Fits m r' c' qs :=
  ⟨f.count.trans cap,fun x h => ⟨(f.shape x h).1,(f.shape x h).2.trans rank⟩⟩

theorem Fits.append {m r c e a b} (f : Fits m r c a) (g : Fits m r e b) : Fits m r (c+e) (a++b) := by
  refine ⟨by simpa using Nat.add_le_add f.count g.count,?_⟩
  intro x hx; exact (List.mem_append.mp hx).elim (f.shape x) (g.shape x)

theorem move (o : Oracle) {m d} (B : Mat m d) (U : Change d) (i r : ℕ) (b : Bool) :
    Fits m r 1 (moveAt o B U i r b).calls := by
  rw [moveAt_calls]; exact ⟨by simp,by intro x h; obtain rfl := List.mem_singleton.mp h; exact ⟨rfl,le_rfl⟩⟩

private theorem fold {α β} {m r} (xs : List α) (f : β → α → Run β)
    (step : ∀ v i, Fits m r 1 (f v i).calls ∧ (f v i).calls.length=1) (v : β) :
    Fits m r xs.length (xs.foldlM f v).calls ∧ (xs.foldlM f v).calls.length=xs.length := by
  induction xs generalizing v with
  | nil => exact ⟨⟨le_rfl,fun q h => False.elim (List.not_mem_nil h)⟩,rfl⟩
  | cons x xs ih =>
    let a := f v x
    obtain ⟨fa,la⟩ := step v x
    obtain ⟨fb,lb⟩ := ih a.out
    change Fits m r (xs.length+1) (a.calls++(xs.foldlM f a.out).calls) ∧ (a.calls++(xs.foldlM f a.out).calls).length=xs.length+1
    exact ⟨by simpa only [Nat.add_comm 1] using fa.append fb,by rw [List.length_append,lb,show a.calls.length=1 from la]; omega⟩

def sweepCount (d k : ℕ) := 1+(max (k-1) (d-k)-(d-k)+1)
def tourCount (d k : ℕ) := sweepCount d k+1

theorem sweep (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) :
    Fits m d (sweepCount d k) (primalSweep o B k U).calls ∧
      (primalSweep o B k U).calls.length=sweepCount d k := by
  let q := d-k
  let a := moveAt o B U 0 q false
  let xs := List.range (max (k-1) q-q+1)
  let f := fun (T : Change d) (j : ℕ) => moveAt o B T (q+j) (d-(q+j)) false
  obtain ⟨ft,lt⟩ := fold xs f (fun v i => ⟨(move o B v (q+i) _ false).mono (Nat.sub_le ..) le_rfl,
    by rw [show f v i=moveAt o B v (q+i) (d-(q+i)) false from rfl,moveAt_calls]; rfl⟩) a.out
  let fh := (move o B U 0 q false).mono (Nat.sub_le ..) le_rfl
  change Fits m d _ (a.calls++(xs.foldlM f a.out).calls) ∧ (a.calls++(xs.foldlM f a.out).calls).length=_
  have one : a.calls.length=1 := by rw [show a=moveAt o B U 0 q false from rfl,moveAt_calls]; rfl
  exact ⟨by simpa [sweepCount,xs,q] using fh.append ft,by rw [List.length_append,one,lt]; simp [xs,q,sweepCount]⟩

theorem tour_calls (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) :
    let p := primalSweep o B k U
    (tour o B k U).calls=p.calls++(moveAt o B p.out 1 (d-k) true).calls := by
  intro p
  simp only [tour,bind_calls,arithmetic,List.nil_append]
  split <;> simp [p,pure_calls]

theorem tourBound (o : Oracle) {m d} (B : Mat m d) (k : ℕ) (U : Change d) :
    Fits m d (tourCount d k) (tour o B k U).calls ∧ (tour o B k U).calls.length=tourCount d k := by
  rw [tour_calls]
  obtain ⟨h,eq⟩ := sweep o B k U
  exact ⟨h.append ((move o B _ 1 (d-k) true).mono (Nat.sub_le ..) le_rfl),by simp [eq,moveAt_calls,tourCount]⟩

theorem loopBound (o : Oracle) {m d} (B : Mat m d) (k n : ℕ) (U : Change d) :
    Fits m d (n*tourCount d k) (slideLoop o B k n U).calls := by
  induction n generalizing U with
  | zero => exact ⟨by simp [slideLoop,paid],by simp [slideLoop,paid]⟩
  | succ n ih =>
    simp only [slideLoop,bind_calls]
    have h := (tourBound o B k U).1
    revert h
    generalize tour o B k U=r
    intro h
    obtain ⟨⟨flag,V⟩,ops,calls,peak⟩ := r
    cases flag
    · simpa [Nat.succ_mul] using h.mono le_rfl (show tourCount d k≤(n+1)*tourCount d k by rw [Nat.succ_mul]; omega)
    · simpa only [Nat.succ_mul,Bool.true_eq,ite_true,Nat.add_comm (tourCount d k)] using h.append (ih V)

def rounds {m d} (B : Mat m d) (k : ℕ) := (prefixVolume (denominator B) B (d-k)).num.natAbs.size+1

theorem shortBound (o : Oracle) {m d} (B : Mat m d) (k : ℕ) :
    Fits m (max d k) (rounds B k*tourCount d k+1) (shortVia o B k).calls := by
  let u := slide o B k
  let H := C5.block (applyChange B u.out) 0 k
  have first : Fits m d (rounds B k*tourCount d k) u.calls := by
    simpa only [u,slide,bind_calls,arithmetic,List.nil_append,rounds] using loopBound o B k (rounds B k) 1
  have last : Fits m (max d k) 1 [record o H] :=
    ⟨by simp,by intro x hx; obtain rfl := List.mem_singleton.mp hx; exact ⟨rfl,Nat.le_max_right ..⟩⟩
  have eq : (shortVia o B k).calls=u.calls++[record o H] := by
    simp only [shortVia,bind_calls,C5.ArithmeticProof.matRead,query,arithmetic,pure_calls,List.nil_append,
      List.append_nil,u,H,record]
  rw [eq]; exact (first.mono (Nat.le_max_left ..) le_rfl).append last

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHistory
