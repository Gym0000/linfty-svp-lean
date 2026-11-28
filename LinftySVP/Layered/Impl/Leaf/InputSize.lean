import LinftySVP.Layered.Impl.Leaf.Wire
import LinftySVP.Layered.Impl.Prime.Size

/-! Recover the exact public tagged matrix length from the canonical pairs
in the frozen input, with one actual charged scan of those words. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.InputSize

open Algorithm Structured Model Kit
open Prime.Prepare (sizeOf sizeCells size_path pairs pairs_length entries_length
  scanCost pairCost scan_cost_eq)

private def seed : Ops :=
  [.const 3 1,.const 4 2,.const 5 0,.add 170 0 4,.mul 175 27 27,.mul 171 175 4]
private def initial : Ops :=
  [.const 176 4,.mul 172 172 176,.add 172 172 4,.const 176 3,.mul 175 175 176,.add 172 172 175]
private def fetch : Ops := [.load 173 170]
private def tick : Ops := [.mul 174 174 4,.add 172 172 174,.add 170 170 3,.sub 171 171 3]
private def iter : Text := .seq (block fetch) (.seq (sizeOf 173 174) (block tick))
private def scan : Text := .whilePos 171 iter
def code : Text := .seq (block seed) (.seq (sizeOf 27 172) (.seq (block initial) scan))
def writes : Finset ℕ := {3,4,5,38,256} ∪ Finset.Icc 170 176

def mass (xs : List ℤ) := (xs.map bits).sum

private theorem scan_eq (xs : List ℚ) :
    scanCost xs = 3*xs.length+2*mass (pairs xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have n : bits x.num = x.num.natAbs.size := rfl
    have d : bits (x.den : ℤ) = x.den.size := rfl
    have sc : scanCost (x::xs) = pairCost x+scanCost xs := rfl
    have pm : mass (pairs (x::xs)) = bits x.num+(bits (x.den : ℤ)+mass (pairs xs)) := rfl
    rw [sc,pm,List.length_cons]
    unfold pairCost
    omega

theorem tagged_size (a : Input) :
    4*a.n.size+2+3*(a.n*a.n)+2*mass (pairs (entries a.B)) = a.S := by
  have h := scan_cost_eq a
  rw [scan_eq,entries_length] at h
  omega

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "measure_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    seed,initial,fetch,tick,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_Icc,
    ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private structure Cursor (p n acc : ℕ) (m : Memory) : Prop where
  ptr : m 170 = p
  count : m 171 = n
  size : m 172 = acc
  one : m 3 = 1
  two : m 4 = 2
  zero : m 5 = 0

private theorem Cursor.keep {p n c : ℕ} {m u : Memory} {d : Finset ℕ}
    (h : Cursor p n c m) (f : SameOutside d m u)
    (hp : 170 ∉ d) (hn : 171 ∉ d) (hc : 172 ∉ d)
    (h1 : 3 ∉ d) (h2 : 4 ∉ d) (hz : 5 ∉ d) : Cursor p n c u :=
  ⟨(f _ hp).trans h.ptr,(f _ hn).trans h.count,(f _ hc).trans h.size,
    (f _ h1).trans h.one,(f _ h2).trans h.two,(f _ hz).trans h.zero⟩

private theorem seed_path {w : Window} {m : Memory} {n : ℕ}
    (base : m 0 = w.ptr) (dim : m 27 = n) (room : Wire.original w+2*(n*n) ≤ w.hi) :
    let u := evalBlock seed m
    Steps w (block seed) m u 6 ∧ SameOutside writes m u ∧
      u 170 = Wire.original w ∧ u 175 = (n*n : ℕ) ∧ u 171 = (2*(n*n) : ℕ) ∧
      u 3 = 1 ∧ u 4 = 2 ∧ u 5 = 0 := by
  have above := w.above
  change w.ptr+2+2*(n*n) ≤ w.hi at room
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have wb := address_word (w := w) (addr := w.ptr) (by omega)
  have sq := address_word (w := w) (addr := n*n) (by omega)
  have a := Nat.le_mul_self n
  have wd := address_word (w := w) (addr := n) (by omega)
  refine ⟨Steps.block _ (by measure_eval),evalBlock_frame (by unfold writes; measure_eval),?_,?_,?_,?_,?_,?_⟩ <;>
    measure_eval

private theorem initial_path {w : Window} {m : Memory} {n S : ℕ}
    (dimWord : m 172 = n.size) (square : m 175 = (n*n : ℕ)) (two : m 4 = 2)
    (bound : 4*n.size+2+3*(n*n) ≤ S) (sw : bits (S : ℤ) ≤ (w.env 0).width)
    (room : ctl < w.hi) :
    let u := evalBlock initial m
    Steps w (block initial) m u 6 ∧ SameOutside {172,175,176} m u ∧
      u 172 = (4*n.size+2+3*(n*n) : ℕ) := by
  have top : 256 < w.hi := room
  have v {i : ℕ} (hi : i ≤ S) : bits (i : ℤ) ≤ (w.env 0).width := (cast_bits_le hi).trans sw
  have a := v (by omega : n.size ≤ S)
  have b := v (by omega : n*n ≤ S)
  have c : bits ((n.size : ℤ)*4) ≤ (w.env 0).width := by
    rw [mul_comm]; exact_mod_cast v (by omega : 4*n.size ≤ S)
  have d : bits ((n.size : ℤ)*4+2) ≤ (w.env 0).width := by
    rw [mul_comm]; exact_mod_cast v (by omega : 4*n.size+2 ≤ S)
  have e : bits (((n*n : ℕ) : ℤ)*3) ≤ (w.env 0).width := by
    rw [mul_comm]; exact_mod_cast v (by omega : 3*(n*n) ≤ S)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have w3 : bits (3 : ℤ) ≤ (w.env 0).width := address_word (by omega : 3 ≤ w.hi)
  have w4 : bits (4 : ℤ) ≤ (w.env 0).width := address_word (by omega : 4 ≤ w.hi)
  refine ⟨Steps.block _ (by measure_eval),evalBlock_frame (by measure_eval),?_⟩
  push_cast
  measure_eval

private theorem update_path {w : Window} {p n c b S : ℕ} {m : Memory}
    (cur : Cursor p (n+1) c m) (count : m 174 = b)
    (small : c+2*b ≤ S) (sw : bits (S : ℤ) ≤ (w.env 0).width)
    (above : 257 < p) (room : p+1 ≤ w.hi) (dim : n+1 ≤ w.hi) :
    let u := evalBlock tick m
    Steps w (block tick) m u 4 ∧ SameOutside {170,171,172,174} m u ∧
      Cursor (p+1) n (c+2*b) (u.update ctl 1) := by
  obtain ⟨ptr,left,acc,one,two,zero⟩ := cur
  have pw := address_word (w := w) (addr := p) (by omega)
  have nw := address_word (w := w) (addr := n+1) dim
  have v {i : ℕ} (hi : i ≤ S) : bits (i : ℤ) ≤ (w.env 0).width := (cast_bits_le hi).trans sw
  have bw := v (by omega : b ≤ S)
  have cw := v (by omega : c ≤ S)
  have b2 : bits ((b : ℤ)*2) ≤ (w.env 0).width := by
    rw [mul_comm]; exact_mod_cast v (by omega : 2*b ≤ S)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have x : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have control : ctl = 256 := rfl
  refine ⟨Steps.block _ (by measure_eval), evalBlock_frame (by measure_eval),⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
    measure_eval

private theorem iter_path {w : Window} {p n c S : ℕ} {m : Memory} {z : ℤ}
    (cur : Cursor p (n+1) c m) (read : m p = z)
    (bound : c+2*bits z ≤ S) (sw : S ≤ (w.env 0).width)
    (above : 257 < p) (room : p+1 ≤ w.hi) (dim : n+1 ≤ w.hi) :
    ∃ u k, Steps w iter m u k ∧ k ≤ 15+5*bits z ∧ SameOutside writes m u ∧
      Cursor (p+1) n (c+2*bits z) (u.update ctl 1) := by
  have bankRoom : 256 < w.hi := by omega
  have ctlRoom : ctl < w.hi := bankRoom
  have ptr := cur.ptr
  have wp := address_word (w := w) (addr := p) (by omega)
  have wz : bits z ≤ (w.env 0).width := (show bits z ≤ S by omega).trans sw
  have sw' : bits (S : ℤ) ≤ (w.env 0).width := (Nat.size_le.mpr Nat.lt_two_pow_self).trans sw
  let t := evalBlock fetch m
  have phys : Steps w (block fetch) m t 1 := Steps.block _ (by measure_eval)
  have k0 : SameOutside ({173} : Finset ℕ) m t := evalBlock_frame (by measure_eval)
  have value : t 173 = z := by dsimp [t]; measure_eval
  have s0 := cur.keep k0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  obtain ⟨v,i,size,num,frame,width⟩ := size_path (w := w) 173 174
    (by decide) (by decide) (by decide) ctlRoom w2 t s0.zero s0.one s0.two (value ▸ wz)
  have s1 := s0.keep frame (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have length : v 174 = (bits z : ℕ) := by change _ = (z.natAbs.size : ℤ); rw [← value]; exact width
  have cap : i ≤ 5*bits z+10 := by change i ≤ 5*z.natAbs.size+10; rwa [← value]
  obtain ⟨last,keep,obs⟩ := update_path s1 length bound sw' above room dim
  exact ⟨_,1+(i+4),phys.seq (size.seq last),by omega,
    ((k0.mono (by decide : ({173} : Finset ℕ) ⊆ writes)).trans (frame.mono (by decide))).trans
      (keep.mono (by decide)),obs⟩

private theorem scan_path {w : Window} (xs : List ℤ) {p c S : ℕ} {m : Memory}
    (cur : Cursor p xs.length c m) (data : Copy.Stored m p xs)
    (cap : c+2*mass xs ≤ S) (sw : S ≤ (w.env 0).width)
    (above : 257 < p) (room : p+xs.length ≤ w.hi) :
    ∃ u k, Steps w scan m u k ∧ k ≤ 3+18*xs.length+5*mass xs ∧
      SameOutside writes m u ∧ u 172 = (c+2*mass xs : ℕ) := by
  induction xs generalizing p c m with
  | nil =>
    have b : ctl < w.hi := by change 256 < w.hi; simp at room; omega
    have z : m 171 = 0 := cur.count
    have off : ¬ 0 < m 171 := by rw [z]; decide
    have width : bits (m 171) ≤ (w.env 0).width := by rw [z]; exact Nat.zero_le _
    exact ⟨_,3,Steps.whileDone off b width,by rfl,(SameOutside.refl _ _).update (by decide) 1,by
      simpa [mass,Finsupp.update_apply,show ctl = 256 from rfl] using cur.size⟩
  | cons z zs ih =>
    have b : ctl < w.hi := by change 256 < w.hi; simp at room; omega
    have on : 0 < m 171 := by rw [cur.count]; simp
    have dim : zs.length+1 ≤ w.hi := by simp only [List.length_cons] at room; omega
    have ww : bits (m 171) ≤ (w.env 0).width := by rw [cur.count]; exact address_word dim
    have hz : m p = z := by
      have e := data 0 (by simp)
      change m (p+0)=z at e
      simpa using e
    have eq : mass (z::zs) = bits z+mass zs := rfl
    have small : c+2*bits z ≤ S := by omega
    obtain ⟨v,i,step,ib,frame,next⟩ := iter_path cur hz small sw above (by simp at room; omega) dim
    have keep := frame.update (a := ctl) (by decide) 1
    have stable {j : ℕ} (h : 257 < j) : (v.update ctl 1) j = m j := keep j (by simp [writes]; omega)
    have tail : Copy.Stored (v.update ctl 1) (p+1) zs := by
      intro i hi
      have t := data (i+1) (by simpa using hi)
      change m (p+(i+1)) = zs[i] at t
      exact (stable (by omega)).trans (by simpa only [Nat.add_assoc,Nat.add_comm 1 i] using t)
    obtain ⟨u,j,rest,jb,frame',out⟩ := ih next tail (by omega) (by omega)
      (by simp only [List.length_cons] at room; omega)
    refine ⟨u,1+i+2+j,Steps.whileMore on b ww step rest,?_,keep.trans frame',?_⟩
    · simp only [List.length_cons]; omega
    · rw [out,eq]; congr 1; omega

theorem path {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (arg : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (dim : m 27 = a.n) (sw : a.S ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 25+5*a.n.size+36*(a.n*a.n)+5*a.S ∧
      SameOutside writes m u ∧ u 172 = a.S := by
  let xs := pairs (entries a.B)
  have xlen : xs.length = 2*(a.n*a.n) := by simp [xs,pairs_length,entries_length]
  have room := arg.room
  rw [Wire.size] at room
  have enough : Wire.original w+2*(a.n*a.n) ≤ w.hi := by unfold Wire.original; omega
  have above := w.above
  have bankRoom : ctl < w.hi := by change 256 < w.hi; omega
  have total : 4*a.n.size+2+3*(a.n*a.n)+2*mass xs = a.S := tagged_size a
  obtain ⟨first,frame,ptr,square,count,one,two,zero⟩ := seed_path arg.base dim enough
  let v := evalBlock seed m
  have dn : v 27 = a.n := (frame 27 (by decide)).trans dim
  have ww : bits (v 27) ≤ (w.env 0).width := dn ▸ address_word (show a.n ≤ w.hi by
    have nSq : a.n ≤ a.n*a.n := Nat.le_mul_of_pos_right _ a.valid.1
    omega)
  obtain ⟨t,j,measure,jb,sf,size⟩ := size_path (w := w) 27 172 (by decide) (by decide) (by decide)
    bankRoom (address_word (by omega : 2 ≤ w.hi)) v zero one two ww
  have bitsN : (v 27).natAbs.size = a.n.size := by rw [dn,Int.natAbs_natCast]
  change j ≤ 5*(v 27).natAbs.size+10 at jb
  change t 172 = ((v 27).natAbs.size : ℕ) at size
  rw [bitsN] at jb size
  have sw' : bits (a.S : ℤ) ≤ (w.env 0).width := (Nat.size_le.mpr Nat.lt_two_pow_self).trans sw
  obtain ⟨second,keep,init⟩ := initial_path size ((sf 175 (by decide)).trans square)
    ((sf 4 (by decide)).trans two) (by omega) sw' bankRoom
  have preserved := ((frame.trans (sf.mono (by decide))).trans (keep.mono (by decide)))
  have offset (i : ℕ) (hi : 257 < i) : i ∉ writes := by simp [writes]; omega
  have s : Cursor (Wire.original w) xs.length (4*a.n.size+2+3*(a.n*a.n)) (evalBlock initial t) := by
    have stay (i : ℕ) (a : i ∉ ({172,175,176} : Finset ℕ)) (b : i ∉ sizeCells 172) :=
      (keep i a).trans (sf i b)
    refine ⟨(stay 170 (by decide) (by decide)).trans ptr,?_,init,
      (stay 3 (by decide) (by decide)).trans one,(stay 4 (by decide) (by decide)).trans two,
      (stay 5 (by decide) (by decide)).trans zero⟩
    rw [xlen]
    exact (stay 171 (by decide) (by decide)).trans count
  have old := (Wire.fields arg).original
  have data : Copy.Stored (evalBlock initial t) (Wire.original w) xs := by
    intro i hi
    apply Eq.trans (preserved _ (offset _ (by unfold Wire.original; omega)))
    exact old i hi
  obtain ⟨u,k,last,kb,fr,out⟩ := scan_path xs s data (by omega) sw
    (by unfold Wire.original; omega) (by simpa [xlen] using enough)
  refine ⟨u,6+(j+(6+k)),first.seq (measure.seq (second.seq last)),?_,preserved.trans fr,?_⟩
  · rw [xlen] at kb
    omega
  · rwa [total] at out

end LinftySVP.Layered.Main.Impl.Leaf.InputSize
