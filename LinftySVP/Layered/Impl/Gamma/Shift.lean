import LinftySVP.Layered.Impl.Kit

/-! The right shift used to make room for the success tag, modulus and
digits. Copy from the end so overlapping intervals do not lose input words. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Shift
open Algorithm Structured Kit

def body : Ops :=
  [.sub 80 80 9, .sub 81 81 9, .load 82 80, .store 81 82, .sub 83 83 9]

def code : Text := .whilePos 83 (block body)
def writes (dst n : ℕ) : Finset ℕ := insert ctl
  (Finset.Icc 80 83 ∪ Finset.Ico dst (dst+n))

structure Room (w : Window) (src dst n : ℕ) : Prop where
  input : 256 < src
  output : 256 < dst
  inputEnd : src+n ≤ w.hi
  outputEnd : dst+n ≤ w.hi
  order : src ≤ dst ∨ dst+n ≤ src

structure Cursor (m : Memory) (src dst left : ℕ) (xs : List ℤ) : Prop where
  one : m 9 = 1
  srcPtr : m 80 = ((src+left : ℕ) : ℤ)
  dstPtr : m 81 = ((dst+left : ℕ) : ℤ)
  count : m 83 = (left : ℤ)
  source : ∀ i (hi : i < xs.length), i < left → m (src+i) = xs[i]
  copied : ∀ i (hi : i < xs.length), left ≤ i → m (dst+i) = xs[i]

private theorem address_width (w : Window) {a : ℕ} (h : a ≤ w.hi) :
    addressBits a ≤ (w.env 0).width := by
  change a.size ≤ w.width + (max w.hi 0).size + 2
  have := Nat.size_le_size h
  simp
  omega

private theorem width_at {w : Window} {xs : List ℤ}
    (h : ∀ z ∈ xs, bits z ≤ (w.env 0).width) (i : ℕ) (hi : i < xs.length) :
    bits xs[i] ≤ (w.env 0).width := h _ (List.getElem_mem hi)

private theorem step {w : Window} {m : Memory} {src dst left : ℕ} {xs : List ℤ}
    (cur : Cursor m src dst (left+1) xs) (hi : left < xs.length)
    (room : Room w src dst xs.length) (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    let u := evalBlock body m
    Steps w (block body) m u 5 ∧ SameOutside (writes dst xs.length) m (u.update ctl 1) ∧
      Cursor (u.update ctl 1) src dst left xs := by
  obtain ⟨inLo,outLo,inHi,outHi,allowed⟩ := room
  let inAddr := src+left
  let outAddr := dst+left
  let z := xs[left]
  have xz : m inAddr = z := cur.source left hi (by omega)
  have readPtr : ((src : ℤ)+(left : ℤ)+1)-1 = (inAddr : ℤ) := by simp [inAddr]
  have writePtr : ((dst : ℤ)+(left : ℤ)+1)-1 = (outAddr : ℤ) := by simp [outAddr]
  have inWord : bits ((src : ℤ)+(left : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (src : ℤ)+left+1 = ((src+left+1 : ℕ) : ℤ) by simp]
    exact address_width w (by omega)
  have outWord : bits ((dst : ℤ)+(left : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (dst : ℤ)+left+1 = ((dst+left+1 : ℕ) : ℤ) by simp]
    exact address_width w (by omega)
  have inCell := address_width w (a := inAddr) (by dsimp [inAddr]; omega)
  have outCell := address_width w (a := outAddr) (by dsimp [outAddr]; omega)
  have cnt : bits ((left : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (left : ℤ)+1 = ((left+1 : ℕ) : ℤ) by simp]
    exact address_width w (by omega)
  have literal : bits (1 : ℤ) ≤ (w.env 0).width := address_width w (a := 1) (by omega)
  have far (j : ℕ) (hj : j ≤ 256) : inAddr ≠ j ∧ j ≠ outAddr := by
    dsimp [inAddr,outAddr]
    omega
  have newIn : ((src : ℤ)+((left : ℤ)+1)-1) = (inAddr : ℤ) := by rw [← add_assoc]; exact readPtr
  have newOut : ((dst : ℤ)+((left : ℤ)+1)-1) = (outAddr : ℤ) := by rw [← add_assoc]; exact writePtr
  have inWord' : bits ((src : ℤ)+((left : ℤ)+1)) ≤ (w.env 0).width := by rwa [← add_assoc]
  have outWord' : bits ((dst : ℤ)+((left : ℤ)+1)) ≤ (w.env 0).width := by rwa [← add_assoc]
  have safe : safeBlock w body m := by
    simp [body, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, cur.one, cur.srcPtr, cur.dstPtr, cur.count,
      newIn,newOut,far,xz,inWord',outWord',inCell,outCell,cnt,literal,(width_at width left hi),z]
    all_goals dsimp [inAddr,outAddr] at *
    all_goals omega
  have touched : writesIn (writes dst xs.length) body m := by
    simp [body, writes, writesIn, Named.Op.lower, bank, Op.writeAddress, Op.eval,
      Finsupp.update_apply, cur.one, cur.dstPtr, newOut, outAddr]
    omega
  have f := (evalBlock_frame touched).update (Finset.mem_insert_self ..) 1
  have preserve (i : ℕ) (hi : 256 < i) (ne : i ≠ outAddr) :
      ((evalBlock body m).update ctl 1) i = m i := by
    have reg (j : ℕ) (hj : j ≤ 256) : i ≠ j := by omega
    simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.srcPtr, cur.dstPtr, cur.count, newIn,newOut,far,ne,reg,show ctl = 256 from rfl]
  refine ⟨Steps.block _ safe, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.dstPtr, newOut, far, show ctl = 256 from rfl]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.dstPtr, cur.srcPtr, newIn, newOut, far, show ctl = 256 from rfl]
    simp [inAddr]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.dstPtr, newOut, far, show ctl = 256 from rfl]
    simp [outAddr]
  · simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      cur.one, cur.dstPtr, cur.count, newOut, far, show ctl = 256 from rfl]
  · intro i ix il
    exact (preserve _ (by omega) (by (dsimp [outAddr]; omega))).trans (cur.source i ix (by omega))
  · intro i ix il
    by_cases e : i = left
    · subst i
      have reg (j : ℕ) (hj : j ≤ 256) : outAddr ≠ j := by dsimp [outAddr]; omega
      change ((evalBlock body m).update ctl 1) outAddr = z
      simp [body, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
        cur.one, cur.srcPtr, cur.dstPtr, newIn, newOut, far, reg, xz, show ctl = 256 from rfl]
    · exact (preserve _ (by omega) (by dsimp [outAddr]; omega)).trans (cur.copied i ix (by omega))

private theorem loop {w : Window} {src dst : ℕ} {xs : List ℤ}
    (room : Room w src dst xs.length) (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    ∀ left ≤ xs.length, ∀ m, Cursor m src dst left xs →
      ∃ u, Steps w code m u (8*left+3) ∧ SameOutside (writes dst xs.length) m u ∧
        ∀ i (hi : i < xs.length), u (dst+i) = xs[i] := by
  have high := room.output
  have end' := room.outputEnd
  have ctl := show Main.ctl < w.hi from by change 256 < _; omega
  intro left
  induction left with
  | zero =>
    intro _ m c
    have off : ¬0 < m 83 := by simp [c.count]
    have zero : bits (m 83) ≤ (w.env 0).width := by simp [c.count, show bits (0 : ℤ) = 0 from rfl]
    refine ⟨_,Steps.whileDone off ctl zero,(SameOutside.refl _ _).update (Finset.mem_insert_self ..) 1,?_⟩
    intro i hi
    simpa [Finsupp.update_apply,show Main.ctl = 256 from rfl,show dst+i ≠ 256 by omega]
      using c.copied i hi (Nat.zero_le _)
  | succ left ih =>
    intro h m c
    have pos : 0 < m 83 := by rw [c.count]; omega
    have word : bits (m 83) ≤ (w.env 0).width := c.count ▸ address_width w (by omega)
    obtain ⟨first,frame,next⟩ := step c (by omega) room width
    obtain ⟨u,after,keep,out⟩ := ih (by omega) _ next
    refine ⟨u,?_ , frame.trans keep,out⟩
    rw [code,show 8*(left+1)+3 = 1+5+2+(8*left+3) by rw [Nat.mul_succ]; omega]
    exact Steps.whileMore (r := (83 : Fin 256)) pos ctl word first after

/-- The pointers in 80 and 81 initially point one past their intervals. -/
theorem run {w : Window} {m : Memory} {src dst : ℕ} {xs : List ℤ}
    (room : Room w src dst xs.length) (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width)
    (one : m 9 = 1) (srcAddr : m 80 = ((src+xs.length : ℕ) : ℤ))
    (dest : m 81 = ((dst+xs.length : ℕ) : ℤ)) (count : m 83 = (xs.length : ℤ))
    (source : ∀ i (hi : i < xs.length), m (src+i) = xs[i]) :
    ∃ u, Steps w code m u (8*xs.length+3) ∧ SameOutside (writes dst xs.length) m u ∧
      ∀ i (hi : i < xs.length), u (dst+i) = xs[i] :=
  loop room width _ le_rfl _ ⟨one,srcAddr,dest,count,fun i hi _ => source i hi,
    fun _ hi a => (Nat.not_le_of_lt hi a).elim⟩

end LinftySVP.Layered.Main.Impl.Gamma.Shift
