import LinftySVP.Layered.Impl.Leaf.Geometry

/-! Scan the actual contiguous rational point. Every half-open coordinate
contributes to the guard flag, including coordinates after a rejection. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.Cube

open Algorithm Structured Model Kit ReduceBasis

private def setup : Ops := [.const 3 1,.const 153 1,.const 154 2]
private def read : Ops := [.add 152 151 153,.load 10 151,.load 11 152]
private def tick : Ops := [.mul 3 3 62,.add 151 151 154,.sub 150 150 153]
private def body : Text := .seq (block read) (.seq Geometry.faceCode (block tick))
private def loop : Text := .whilePos 150 body
def code : Text := .seq (block setup) loop
def writes : Finset ℕ := Geometry.faceWrites ∪ {3,10,11,150,151,152,153,154,256}

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "cube_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    setup,read,tick,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem writes_bank {i : ℕ} (h : i ∈ writes) : i < 258 := by
  simp [writes,Geometry.faceWrites,show ctl = 256 from rfl,Finset.mem_Icc] at h
  omega

private structure Cursor (m : Memory) (p n : ℕ) (R : ℚ) : Prop where
  ptr : m 151 = p
  left : m 150 = n
  one : m 153 = 1
  two : m 154 = 2
  flag : m 3 = 0 ∨ m 3 = 1
  radius : Rational.Pair m 57 R

private theorem Cursor.keep {d : Finset ℕ} {m u : Memory} {p n : ℕ} {R : ℚ}
    (h : Cursor m p n R) (frame : SameOutside d m u)
    (hp : 151 ∉ d) (hl : 150 ∉ d) (h₁ : 153 ∉ d) (h₂ : 154 ∉ d)
    (hf : 3 ∉ d) (hr : 57 ∉ d) (hd : 58 ∉ d) : Cursor u p n R :=
  ⟨(frame _ hp).trans h.ptr,(frame _ hl).trans h.left,(frame _ h₁).trans h.one,
    (frame _ h₂).trans h.two,by rw [frame _ hf]; exact h.flag,
    ⟨(frame _ hr).trans h.radius.num,(frame _ hd).trans h.radius.den⟩⟩

def Stored (m : Memory) (p : ℕ) (xs : List ℚ) :=
  ∀ i (hi : i < xs.length), Rational.Pair m (p+2*i) xs[i]

private theorem read_path {w : Window} {m : Memory} {p n B : ℕ} {x R : ℚ}
    (cur : Cursor m p n R) (data : Rational.Pair m p x) (word : Rational.Width x B)
    (above : 257 < p) (room : p+1 < w.hi) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock read m
    Steps w (block read) m u 3 ∧ SameOutside {10,11,152} m u ∧ Rational.Pair u 10 x := by
  have ptr := cur.ptr
  have one := cur.one
  have pi : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have pw := address_word (w := w) (addr := p) (by omega)
  have pws := address_word room.le
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have apart (i : ℕ) (hi : i < 258) : p ≠ i := by omega
  obtain ⟨num,den⟩ := data
  obtain ⟨wn,wd⟩ := word
  refine ⟨Steps.block _ (by cube_eval),evalBlock_frame (by cube_eval),⟨?_,?_⟩⟩ <;> cube_eval

private theorem tick_path {w : Window} {m : Memory} {p n : ℕ} {R : ℚ}
    (cur : Cursor m p (n+1) R) (face : m 62 = 0 ∨ m 62 = 1)
    (above : 257 < p) (room : p+2 ≤ w.hi) (dim : n+1 ≤ w.hi) :
    let u := evalBlock tick m
    Steps w (block tick) m u 3 ∧ SameOutside {3,150,151} m u ∧
      Cursor u (p+2) n R ∧ (u 3 = 1 ↔ m 3 = 1 ∧ m 62 = 1) := by
  obtain ⟨ptr,left,one,two,flag,rad⟩ := cur
  have p' : (p : ℤ)+2 = (p+2 : ℕ) := by omega
  have n' : ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) := by omega
  have pw := address_word (w := w) (addr := p) (by omega)
  have nw := address_word (w := w) (addr := n+1) dim
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have fw : bits (m 3) ≤ (w.env 0).width := by rcases flag with h|h <;> rw [h] <;> assumption
  have cw : bits (m 62) ≤ (w.env 0).width := by rcases face with h|h <;> rw [h] <;> assumption
  have frame : SameOutside {3,150,151} m (evalBlock tick m) := evalBlock_frame (by cube_eval)
  have mult : evalBlock tick m 3 = m 3*m 62 := by cube_eval
  have out : evalBlock tick m 3 = 0 ∨ evalBlock tick m 3 = 1 := by
    rw [mult]
    rcases flag with h|h <;> rcases face with j|j <;> simp [h,j]
  have eq : evalBlock tick m 3 = 1 ↔ m 3 = 1 ∧ m 62 = 1 := by
    rw [mult]
    rcases flag with h|h <;> rcases face with j|j <;> simp [h,j]
  refine ⟨Steps.block _ (by cube_eval), frame,
    ⟨?_,?_,(frame 153 (by decide)).trans one,(frame 154 (by decide)).trans two,out,
      ⟨(frame 57 (by decide)).trans rad.num,(frame 58 (by decide)).trans rad.den⟩⟩,eq⟩ <;> cube_eval

private theorem body_path {w : Window} {m : Memory} {p n B : ℕ} {x R : ℚ}
    (cur : Cursor m p (n+1) R) (word : Rational.Width x B) (radius : Rational.Width R B)
    (data : Rational.Pair m p x) (above : 257 < p) (room : p+2 ≤ w.hi)
    (dim : n+1 ≤ w.hi) (fit : 2*B+2 ≤ (w.env 0).width) :
    ∃ u k, Steps w body m u k ∧ k ≤ 21 ∧ SameOutside writes m u ∧ Cursor u (p+2) n R ∧
      (u 3 = 1 ↔ m 3 = 1 ∧ -R ≤ x ∧ x < R) := by
  have ctlRoom : ctl < w.hi := by change 256 < w.hi; omega
  obtain ⟨load,lf,lo⟩ := read_path (w := w) cur data word above (by omega) (by omega)
  have mid := cur.keep lf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨v,k,face,kb,ff,result,flag⟩ := Geometry.face_path lo mid.radius word radius ctlRoom fit
  have cur' := mid.keep ff (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨last,tf,out,eq⟩ := tick_path cur' flag above room dim
  have keep := (lf.mono (by decide : ({10,11,152} : Finset ℕ) ⊆ writes)).trans (ff.mono Finset.subset_union_left)
  refine ⟨_,3+(k+3),load.seq (face.seq last),by omega,keep.trans (tf.mono (by decide)),out,?_⟩
  rw [eq,(ff 3 (by decide)).trans (lf 3 (by decide)),result]

private theorem scan {w : Window} {B : ℕ} {R : ℚ} (radius : Rational.Width R B)
    (fit : 2*B+2 ≤ (w.env 0).width) (xs : List ℚ) {m : Memory} {p : ℕ}
    (cur : Cursor m p xs.length R) (data : Stored m p xs)
    (above : 257 < p) (space : p+2*xs.length ≤ w.hi)
    (word : ∀ x ∈ xs, Rational.Width x B) :
    ∃ u k, Steps w loop m u k ∧ k ≤ 3+24*xs.length ∧ SameOutside writes m u ∧
      (u 3 = 1 ↔ m 3 = 1 ∧ ∀ x ∈ xs, -R ≤ x ∧ x < R) ∧ (u 3 = 0 ∨ u 3 = 1) := by
  induction xs generalizing p m with
  | nil =>
    have room : ctl < w.hi := by change 256 < w.hi; simp at space; omega
    have hz : m 150 = 0 := cur.left
    have c : ctl = 256 := rfl
    have off : ¬ 0 < m 150 := by rw [hz]; decide
    have wid : bits (m 150) ≤ (w.env 0).width := by rw [hz]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone off room wid,by simp,(SameOutside.refl writes m).update
      (by rw [c]; simp [writes]) 1,?_,?_⟩
    · simp [Finsupp.update_apply,c]
    · simpa [Finsupp.update_apply,c] using cur.flag
  | cons x xs ih =>
    have ctlRoom : ctl < w.hi := by change 256 < w.hi; simp at space; omega
    have c : ctl = 256 := rfl
    simp only [List.length_cons] at cur space
    have cnt := cur.left
    have on : 0 < m 150 := by rw [cnt]; positivity
    have wid : bits (m 150) ≤ (w.env 0).width := by rw [cnt]; exact address_word (by omega)
    have head : Rational.Pair m p x := by
      have h := data 0 (by simp)
      change Rational.Pair m (p+2*0) x at h
      simpa only [Nat.mul_zero,Nat.add_zero] using h
    obtain ⟨v,k,h,kb,keep,next,live⟩ := body_path cur (word x (by simp)) radius head above
      (by omega) (by omega) fit
    have saved := keep.update (a := ctl) (by rw [c]; simp [writes]) 1
    have after : Cursor (v.update ctl 1) (p+2) xs.length R :=
      next.keep ((SameOutside.refl ({ctl} : Finset ℕ) v).update (by simp) 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have rest : Stored (v.update ctl 1) (p+2) xs := by
      intro i hi
      have e : p+2+2*i = p+2*(i+1) := by omega
      rw [e]
      have old := data (i+1) (by simpa using hi)
      exact ⟨(saved _ (fun h => by have := writes_bank h; omega)).trans old.num,
        (saved _ (fun h => by have := writes_bank h; omega)).trans old.den⟩
    obtain ⟨u,j,g,jb,keep',isInside,flag⟩ := ih after rest (by omega) (by omega)
      (fun x hx => word x (by simp [hx]))
    refine ⟨u,1+k+2+j,Steps.whileMore on ctlRoom wid h g,by simp only [List.length_cons] at *; omega,
      saved.trans keep',?_,flag⟩
    rw [isInside]
    simp only [Finsupp.update_apply,c,Nat.reduceEqDiff,ite_false,live,List.mem_cons,or_imp,forall_and,forall_eq]
    tauto

theorem path {w : Window} {m : Memory} {n p B : ℕ} (v : Vec n) (R : ℚ)
    (left : m 150 = n) (ptr : m 151 = p) (rad : Rational.Pair m 57 R)
    (data : ∀ i : Fin n, Rational.Pair m (p+2*i.val) (v i))
    (word : ∀ i, Rational.Width (v i) B) (radius : Rational.Width R B)
    (above : 257 < p) (space : p+2*n ≤ w.hi) (fit : 2*B+2 ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 6+24*n ∧ SameOutside writes m u ∧
      (u 3 = 1 ↔ v ∈ cube R) ∧ (u 3 = 0 ∨ u 3 = 1) := by
  let xs := List.ofFn v
  let t := evalBlock setup m
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have safe : safeBlock w setup m := by cube_eval
  have written : writesIn writes setup m := by unfold writes; cube_eval
  have same := evalBlock_frame written
  have on : t 3 = 1 := by dsimp [t]; cube_eval
  have rn := rad.num
  have rd := rad.den
  have head : Cursor t p xs.length R := by
    rw [show xs.length = n by simp [xs]]
    refine ⟨?_,?_,?_,?_,Or.inr on,⟨?_,?_⟩⟩
    all_goals dsimp [t]
    all_goals cube_eval
  have stored : Stored t p xs := by
    intro i hi
    have hn : i < n := by simpa [xs] using hi
    have old := data ⟨i,hn⟩
    rw [show xs[i] = v ⟨i,hn⟩ by simp [xs]]
    exact ⟨(same _ (fun h => by have := writes_bank h; omega)).trans old.num,
      (same _ (fun h => by have := writes_bank h; omega)).trans old.den⟩
  have widths : ∀ z ∈ xs, Rational.Width z B := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact word i
  obtain ⟨u,k,steps,bound,frame,result,flag⟩ := scan radius fit xs head stored above
    (by simpa [xs] using space) widths
  refine ⟨u,3+k,(Steps.block _ safe).seq steps,by simp [xs] at bound; omega,same.trans frame,?_,flag⟩
  rw [result,on]
  simp only [true_and,mem_cube]
  exact ⟨fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩),
    fun h y hy => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy; exact h i⟩

end LinftySVP.Layered.Main.Impl.Leaf.Cube
