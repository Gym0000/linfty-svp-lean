import LinftySVP.Layered.Impl.Build.Mask

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Merge.Signed
open scoped BigOperators
open private Controller.sumStep from LinftySVP.Layered.Impl.Build.RightWire
open private Candidate.IntegerPreimage.counted Candidate.Path from LinftySVP.Layered.Impl.Candidate

def partialSum {n : ℕ} (y : ℤ) (c b : Fin n → ℤ) (j : ℕ) :=
  y + ((List.ofFn (fun t => c t*b t)).take j).sum

theorem partial_succ {n : ℕ} (y : ℤ) (c b : Fin n → ℤ) {j : ℕ} (hj : j < n) :
    partialSum y c b (j+1) = partialSum y c b j + c ⟨j,hj⟩*b ⟨j,hj⟩ := by
  simp only [partialSum,List.take_succ_eq_append_getElem (by simpa using hj :
    j < (List.ofFn (fun t => c t*b t)).length),List.sum_append,List.sum_cons,List.sum_nil,
    add_zero,List.getElem_ofFn,add_assoc]

theorem partial_full {n : ℕ} (y : ℤ) (c b : Fin n → ℤ) : partialSum y c b n = y+∑ j, c j*b j := by
  simp [partialSum,List.take_of_length_le (by simp : (List.ofFn (fun j => c j*b j)).length ≤ n),List.sum_ofFn]

abbrev sumCode := block Controller.sumStep
def sumWrites : Finset ℕ := {194,196,198,199,200,201,256}

private theorem sum_item {w : Window} {m : Memory} (p q k : ℕ) (v b acc : ℤ)
    (pp : m 194 = p) (qq : m 196 = q) (cnt : m 198 = (k+1 : ℕ)) (one : m 150 = 1) (init : m 201 = acc)
    (left : m p = v) (right : m q = b) (lo : 257 ≤ p) (lq : 257 ≤ q)
    (ph : p < w.hi) (qh : q < w.hi) (kh : k+1 ≤ w.hi)
    (vw : bits v ≤ (w.env 0).width) (bw : bits b ≤ (w.env 0).width) (pw : bits (v*b) ≤ (w.env 0).width)
    (aw : bits acc ≤ (w.env 0).width) :
    ∃ u, Steps w sumCode m u 7 ∧ SameOutside sumWrites m u ∧ u 194 = (p+1 : ℕ) ∧
      u 196 = (q+1 : ℕ) ∧ u 198 = k ∧ u 201 = acc+v*b := by
  let tr : List Line := [.load 199 194 p v,.load 200 196 q b,.mul 199 199 200 v b,
    .add 201 201 199 acc (v*b),.add 194 194 150 p 1,.add 196 196 150 q 1,.sub 198 198 150 (k+1 : ℕ) 1]
  have ep := Merge.Rank.address_word w ph.le
  have eq := Merge.Rank.address_word w qh.le
  have ek : bits ((k:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast Merge.Rank.address_word w kh
  have eo : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  push_cast at cnt
  have ok : SignedTrace.check w sumWrites tr (PageTrace.initial m) := by
    simp [tr,sumWrites,SignedTrace.check,SignedTrace.legal,SignedTrace.advance,SignedTrace.destReg,
      Line.add,Line.sub,Line.mul,Line.value,Line.dest,Layered.Refines.Arithmetic.eval,PageTrace.initial,
      pp,qq,cnt,one,init,left,right,vw,bw,pw,aw,ek,eo] <;> (repeat' apply And.intro) <;> first | exact ep | exact eq | omega
  obtain ⟨run,fr,out⟩ := SignedTrace.run (by change 256 < _; omega) ok
  let u := evalBlock (tr.map Line.op) m
  have k' : u 198 = ((k+1 : ℕ):ℤ)-1 := out.1 198
  push_cast at k'
  exact ⟨u,run,fr,by exact_mod_cast (out.1 194),by exact_mod_cast (out.1 196),by omega,out.1 201⟩

private structure SumState {n : ℕ} (p q : ℕ) (y : ℤ) (a b : Fin n → ℤ) (j : ℕ) (m : Memory) : Prop where
  pReg : m 194 = (p+j : ℕ)
  qReg : m 196 = (q+j : ℕ)
  cnt : m 198 = (n-j : ℕ)
  one : m 150 = 1
  sum : m 201 = partialSum y a b j
  lhs : ∀ i : Fin n, m (p+i.val) = a i
  rhs : ∀ i : Fin n, m (q+i.val) = b i

theorem sum_loop {n : ℕ} {w : Window} {m : Memory} (p q : ℕ) (y : ℤ) (a b : Fin n → ℤ)
    (plo : 257 ≤ p) (qlo : 257 ≤ q) (ph : p+n ≤ w.hi) (qh : q+n ≤ w.hi)
    (pr : m 194 = p) (qr : m 196 = q) (cnt : m 198 = n) (one : m 150 = 1) (acc : m 201 = y)
    (lhs : ∀ i : Fin n, m (p+i.val) = a i) (rhs : ∀ i : Fin n, m (q+i.val) = b i)
    (aw : ∀ i, bits (a i) ≤ (w.env 0).width) (bw : ∀ i, bits (b i) ≤ (w.env 0).width)
    (pw : ∀ i, bits (a i*b i) ≤ (w.env 0).width) (sw : ∀ j < n, bits (partialSum y a b j) ≤ (w.env 0).width) :
    ∃ u k, Steps w (.whilePos 198 sumCode) m u k ∧ k ≤ 10*n+3 ∧ SameOutside sumWrites m u ∧
      u 201 = y+∑ i, a i*b i ∧ u 194 = (p+n : ℕ) := by
  have initial : SumState p q y a b 0 m := ⟨by simpa using pr,by simpa using qr,by simpa using cnt,
    one,by simpa [partialSum] using acc,lhs,rhs⟩
  have move (j : ℕ) (_ : j ≤ n) (u : Memory) (s : SumState p q y a b j u) :
      SumState p q y a b j (u.update ctl 1) := by
    have keep (r : ℕ) (h : r ≠ 256) : (u.update ctl 1) r = u r := by simp [Finsupp.update_apply,show ctl=256 from rfl,h]
    exact ⟨(keep _ (by decide)).trans s.pReg,(keep _ (by decide)).trans s.qReg,
      (keep _ (by decide)).trans s.cnt,(keep _ (by decide)).trans s.one,(keep _ (by decide)).trans s.sum,
      fun i => (keep _ (by omega)).trans (s.lhs i),fun i => (keep _ (by omega)).trans (s.rhs i)⟩
  have step (j : ℕ) (lt : j < n) (u : Memory) (s : SumState p q y a b j u) :
      Candidate.Path w sumWrites sumCode u 7 (SumState p q y a b (j+1)) := by
    let i : Fin n := ⟨j,lt⟩
    obtain ⟨v,path,fr,nx,ny,nk,sum⟩ := sum_item (w := w) (p+j) (q+j) (n-(j+1)) (a i) (b i)
      (partialSum y a b j) s.pReg s.qReg (by rw [s.cnt]; omega) s.one s.sum (s.lhs i) (s.rhs i)
      (by omega) (by omega) (by omega) (by omega) (by omega) (aw i) (bw i) (pw i) (sw j lt)
    have keep (r : ℕ) (hi : 257 ≤ r) := fr r (by simp [sumWrites]; omega)
    exact ⟨v,7,path,le_rfl,fr,⟨by simpa only [Nat.add_assoc] using nx,by simpa only [Nat.add_assoc] using ny,
      nk,(fr 150 (by decide)).trans s.one,sum.trans (partial_succ y a b lt).symm,
      fun i => (keep _ (by omega)).trans (s.lhs i),fun i => (keep _ (by omega)).trans (s.rhs i)⟩⟩
  obtain ⟨u,k,run,paid,fr,final⟩ := Candidate.IntegerPreimage.counted (r := 198) (w := w)
    (by change 256 < _; omega) (show ctl ∈ sumWrites by decide) (show n ≤ w.hi by omega)
    (SumState p q y a b) (fun _ _ _ s => s.cnt) move step 0 (Nat.zero_le _) m initial
  exact ⟨u,k,run,by omega,fr,final.sum.trans (partial_full y a b),final.pReg⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
