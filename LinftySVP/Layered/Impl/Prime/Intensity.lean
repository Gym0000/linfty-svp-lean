import LinftySVP.Layered.Impl.Prime.Precision

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def intensityCells : Finset ℕ := powerCells ∪ {81,82,83,84,85,86,87,88}
private def searchRegs : Finset ℕ := {84,85,86,87,88,256}
private def midpointOps : Ops := [.add 87 84 85,.ediv 87 87 4,.mul 88 87 87,.mul 88 88 82,.sub 88 81 88]
private def distance : Ops := [.sub 86 85 84,.sub 86 86 3]
private def chooseHalf : Text := .ifPos 88 (move 84 87) (move 85 87)
private def halve : Text := sequence [block midpointOps,chooseHalf,block distance]
private def bisect : Text := .whilePos 86 halve

def IntensityFits (w : Window) (n : ℕ) : Prop :=
  ∀ v ∈ [n,9^n,2^n,3^n,2*3^n,(3^n)^2*2^n,h n,3*h n,2^(3*h n)], bits (v : ℤ) ≤ (w.env 0).width

theorem intensity_fits (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) : IntensityFits w a.n := by
  let n := a.n
  let x := n+a.S+payloadBits a+2
  have dim : n ≤ x := by dsimp [x]; omega
  have x1 : x ≤ x^6 := Nat.le_self_pow (by decide) x
  have pos : 2 ≤ x := by dsimp [x]; omega
  have W : 100*x^6 ≤ (w.env 0).width := fit.trans (by simp [Window.env]; omega)
  have hle : h n ≤ x := by
    have z := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
    dsimp [x,n,payloadBits,bootstrapBits]; omega
  have self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have pow (a e : ℕ) : (a^e).size ≤ e*a.size+1 := Implementation.addressBits_pow_le a e
  have m (u v : ℕ) : (u*v).size ≤ u.size+v.size := Implementation.addressBits_mul_le u v
  have nS := self n; have hi := self (h n); have eh := self (3*h n)
  have three := pow 3 n; have nine := pow 9 n; have twice := m 2 (3^n)
  have big := m ((3^n)^2) (2^n); have sq := pow (3^n) 2
  have two : (2^n).size = n+1 := Nat.size_pow
  have power : (2^(3*h n)).size = 3*h n+1 := Nat.size_pow
  rw [show (3:ℕ).size = 2 by decide] at three
  rw [show (9:ℕ).size = 4 by decide] at nine
  rw [show (2:ℕ).size = 2 by decide] at twice
  change IntensityFits w n
  intro v hv; change v.size ≤ _
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst v <;> omega

private theorem root_iff (n p : ℕ) : rootTest n p ↔ k n ≤ p := by
  constructor
  · intro yes; by_contra! no; exact (Nat.not_le_of_gt (k_min no)) yes
  · intro yes; exact (k_spec n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left yes 2))

private structure Bracket (n lo hi : ℕ) (m : Memory) : Prop where
  lowerRead : m 84 = lo
  upperRead : m 85 = hi
  gap : m 86 = (((hi-lo-1 : ℕ) : ℤ))
  target : m 81 = (9^n : ℕ)
  pow2 : m 82 = (2^n : ℕ)
  zero : m 5 = 0
  one : m 3 = 1
  two : m 4 = 2

private def mid (lo hi : ℕ) := (lo+hi)/2
private def nextLo (n lo hi : ℕ) := if rootTest n (mid lo hi) then lo else mid lo hi
private def nextHi (n lo hi : ℕ) := if rootTest n (mid lo hi) then mid lo hi else hi

private theorem halves (n lo hi : ℕ) (lower : lo < k n) (upper : k n ≤ hi) (gap : lo+1 < hi) :
    nextLo n lo hi < k n ∧ k n ≤ nextHi n lo hi ∧ nextHi n lo hi ≤ hi ∧
      nextHi n lo hi-nextLo n lo hi-1 ≤ (hi-lo-1)/2 := by
  by_cases ok : rootTest n (mid lo hi)
  · have k := (root_iff ..).mp ok; simp only [nextLo,nextHi,ite_eq_left ok]; unfold mid at k ⊢; omega
  · have k : mid lo hi < k n := Nat.lt_of_not_ge (fun h => ok ((root_iff ..).mpr h))
    simp only [nextLo,nextHi,ite_eq_right ok]; unfold mid at k ⊢; omega

private theorem difference_word {w : Window} (p q : ℕ) (wp : bits (p:ℤ) ≤ (w.env 0).width)
    (wq : bits (q:ℤ) ≤ (w.env 0).width) : bits ((p:ℤ)-q) ≤ (w.env 0).width := by
  rcases le_total q p with le|le
  · rw [← Nat.cast_sub le]; exact (cast_bits_le (Nat.sub_le ..)).trans wp
  · rw [← neg_sub (q:ℤ) p,← Nat.cast_sub le]; change (-(↑(q-p) : ℤ)).natAbs.size ≤ _
    rw [Int.natAbs_neg,Int.natAbs_natCast]; exact (cast_bits_le (Nat.sub_le ..)).trans wq

set_option maxHeartbeats 1100000
private theorem midpoint {w n lo hi} (m : Memory) (h : Bracket n lo hi m) (room : 256 < w.hi)
    (space : IntensityFits w n) (ab : lo ≤ hi) (bound : hi ≤ 3^n) :
    let x := evalBlock midpointOps m
    Steps w (block midpointOps) m x 5 ∧ SameOutside ({87,88}:Finset ℕ) m x ∧
      x 87 = (mid lo hi : ℕ) ∧ x 88 = ((9^n : ℕ) : ℤ)-↑((mid lo hi)^2*2^n : ℕ) := by
  have big : bits (↑((3^n)^2*2^n : ℕ) : ℤ) ≤ _ := space _ (by simp)
  have base : addressBits (3^n) ≤ _ := space _ (by simp)
  have w9 : bits ((9:ℤ)^n) ≤ _ := space (9^n) (by simp)
  have w2 : bits ((2:ℤ)^n) ≤ _ := space (2^n) (by simp)
  have lit : bits (2:ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have low : addressBits lo ≤ _ := (cast_bits_le (ab.trans bound)).trans base
  have high : addressBits hi ≤ _ := (cast_bits_le bound).trans base
  have sum : bits ((lo:ℤ)+hi) ≤ _ := (cast_bits_le (by omega : lo+hi ≤ 2*3^n)).trans (space _ (by simp))
  have midBound : mid lo hi ≤ 3^n := by unfold mid; omega
  have half : bits (((lo:ℤ)+hi)/2) ≤ _ := (cast_bits_le midBound).trans base
  have sqr := Nat.pow_le_pow_left midBound 2
  have ws : bits ((((lo:ℤ)+hi)/2)*(((lo:ℤ)+hi)/2)) ≤ (w.env 0).width := by
    change bits ((mid lo hi*mid lo hi : ℕ) : ℤ) ≤ _
    rw [← sq]
    exact (cast_bits_le (sqr.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)))).trans big
  have wp : bits (((((lo:ℤ)+hi)/2)*(((lo:ℤ)+hi)/2))*(2:ℤ)^n) ≤ (w.env 0).width := by
    change bits (((mid lo hi*mid lo hi)*2^n : ℕ) : ℤ) ≤ _
    rw [← sq]; exact (cast_bits_le (Nat.mul_le_mul_right (2^n) sqr)).trans big
  have first : safeBlock w midpointOps m := by
    simp [midpointOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h.lowerRead,h.upperRead,h.two,h.pow2,h.target,low,high,sum,half,lit,w9,w2,ws,wp]; omega
  refine ⟨Steps.block _ first,evalBlock_frame (ops := midpointOps) (by
    simp [writesIn,midpointOps,Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩
  · simp [midpointOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.lowerRead,h.upperRead,h.two,mid]
  · simp [midpointOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.lowerRead,h.upperRead,h.two,h.pow2,h.target,mid,sq]

private theorem half_path {w n lo hi} (m : Memory) (h : Bracket n lo hi m) (room : 256 < w.hi)
    (space : IntensityFits w n) (lower : lo < k n) (upper : k n ≤ hi) (cap : hi ≤ 3^n) (enough : lo+1 < hi) :
    ∃ u j, Steps w halve m u j ∧ j ≤ 11 ∧ SameOutside searchRegs m u ∧ Bracket n (nextLo n lo hi) (nextHi n lo hi) u := by
  let x := evalBlock midpointOps m
  obtain ⟨before,kx,middle,test⟩ := midpoint m h room space (by omega) cap
  have base := space (3^n) (by simp)
  have sz (a : ℕ) (ha : a ≤ 3^n) : bits (a:ℤ) ≤ (w.env 0).width := (cast_bits_le ha).trans base
  have midBound : mid lo hi ≤ 3^n := by unfold mid; omega
  have product := (cast_bits_le (Nat.mul_le_mul_right (2^n) (Nat.pow_le_pow_left midBound 2))).trans
    (space ((3^n)^2*2^n) (by simp))
  have wt : bits (x 88) ≤ _ := test ▸ difference_word _ _ (space (9^n) (by simp)) product
  have wz : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have zero : x 5 = 0 := (kx 5 (by decide)).trans h.zero
  have midRead : x 87 = mid lo hi := middle
  have moved (dst : Reg) : Steps w (move dst 87) x (x.update dst.val (mid lo hi : ℕ)) 1 := by
    have wd := dst.isLt
    simpa [move,Named.Op.lower,bank,Op.eval,midRead,zero] using (Steps.atom (m := x) (w := w) (.add dst 87 5)
      (by intro d; simp [Named.Op.lower]) (by
        have wmid : addressBits (mid lo hi) ≤ _ := sz (mid lo hi) (by unfold mid; omega)
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,midRead,zero,wmid,wz]; omega))
  have order : 0 < x 88 ↔ ¬rootTest n (mid lo hi) := by
    rw [test,rootTest,Nat.mul_comm (2^n)]; exact_mod_cast (by omega : 0 < (((9^n : ℕ) : ℤ)-↑((mid lo hi)^2*2^n : ℕ)) ↔
      ¬((9^n : ℕ) : ℤ) ≤ ↑((mid lo hi)^2*2^n : ℕ))
  have choose : ∃ v k, Steps w chooseHalf x v k ∧ k ≤ 4 ∧ SameOutside searchRegs x v ∧
      v 84 = nextLo n lo hi ∧ v 85 = nextHi n lo hi := by
    by_cases test : rootTest n (mid lo hi)
    · have branch := Steps.ifFalse (r := (88:Reg)) (a := move 84 87) (m := x)
        (fun gt => (order.mp gt) test) room wt (moved 85)
      refine ⟨_,4,branch,le_rfl,((SameOutside.refl _ x).update (a := 85) (by decide) _).update (a := ctl) (by decide) 1,?_,?_⟩
      · simpa [nextLo,test,show ctl = 256 from rfl,Finsupp.update_apply] using (kx 84 (by decide)).trans h.lowerRead
      · simp [nextHi,test,show ctl = 256 from rfl,Finsupp.update_apply]
    · exact ⟨_,2,Steps.ifTrue (r := (88:Reg)) (b := move 85 87) (m := x) (order.mpr test) room wt (moved 84),
        by decide,(SameOutside.refl _ x).update (a := 84) (by decide) _,
        by simp [nextLo,test],by simpa [nextHi,test,Finsupp.update_apply] using (kx 85 (by decide)).trans h.upperRead⟩
  obtain ⟨v,k,branch,bk,kv,lo',hi'⟩ := choose
  have keep := (kx.mono (by decide : ({87,88}:Finset ℕ) ⊆ searchRegs)).trans kv
  obtain ⟨nextLoLt,nextHiLe,smaller,_⟩ := halves n lo hi lower upper enough
  have lwr := sz _ (nextLoLt.le.trans (nextHiLe.trans (smaller.trans cap)))
  have hgr := sz _ (smaller.trans cap)
  have wL : addressBits (nextLo n lo hi) ≤ _ := lwr
  have wH : addressBits (nextHi n lo hi) ≤ _ := hgr
  have one := (keep 3 (by decide)).trans h.one
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  let u := evalBlock distance v
  have stop := Steps.block (w := w) (m := v) distance (by
    simp [distance,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
      lo',hi',one,w1,wL,wH,(difference_word _ _ hgr lwr)]; omega)
  have endF : SameOutside ({86}:Finset ℕ) v u := evalBlock_frame (ops := distance) (by
    simp [writesIn,distance,Named.Op.lower,bank,Op.writeAddress])
  have fr := keep.trans (endF.mono (by decide))
  refine ⟨u,_,before.seq (branch.seq (stop.seq (Steps.skip w u))),by change 5+(k+(2+0)) ≤ _; omega,fr,
    (endF _ (by decide)).trans lo',(endF _ (by decide)).trans hi',?_,
    (fr _ (by decide)).trans h.target,(fr _ (by decide)).trans h.pow2,(fr _ (by decide)).trans h.zero,
    (fr _ (by decide)).trans h.one,(fr _ (by decide)).trans h.two⟩
  simp [u,distance,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lo',hi',one]; omega

private theorem half_size {v : ℕ} (h : 0 < v) : (v/2).size+1 = v.size := by
  have l := congrArg List.length (Preprocessing.NatEncoding.bits_cons v h)
  simpa only [List.length_cons,Nat.size_eq_bits_len] using l.symm

private theorem bisect_path {w n lo hi} (m : Memory) (h : Bracket n lo hi m) (room : 256 < w.hi)
    (space : IntensityFits w n) (lower : lo < k n) (upper : k n ≤ hi) (bound : hi ≤ 3^n) :
    ∃ u j, Steps w bisect m u j ∧ j ≤ 14*(hi-lo-1).size+3 ∧ SameOutside searchRegs m u ∧ u 85 = k n := by
  generalize eqn : hi-lo-1 = gap
  induction gap using Nat.strong_induction_on generalizing lo hi m with
  | h gap ih =>
    by_cases empty : gap = 0
    · have off : m 86 = 0 := by rw [h.gap,eqn,empty]; rfl
      have run := Steps.whileDone (w := w) (r := (86:Reg)) (m := m) (body := halve) (by change ¬0 < m 86; omega)
        room (off ▸ (show bits (0:ℤ) ≤ _ from Nat.zero_le _))
      have final : hi = k n := by omega
      exact ⟨_,3,run,by simp [empty],(SameOutside.refl _ _).update (a := ctl) (by decide) 1,
        by simpa [show ctl = 256 from rfl,Finsupp.update_apply,final] using h.upperRead⟩
    · have pos : 0 < hi-lo-1 := by omega
      obtain ⟨u,j,step,cost,fr,h'⟩ := half_path m h room space lower upper bound (by omega)
      let z := u.update ctl 1
      have keep : SameOutside searchRegs m z := fr.update (by decide) 1
      have transfer : Bracket n (nextLo n lo hi) (nextHi n lo hi) z := by
        obtain ⟨lo,hi,g,tar,pw,zero,one,two⟩ := h'
        constructor <;> simp [z,show ctl = 256 from rfl,Finsupp.update_apply, *]
      obtain ⟨a,b,c,shrink⟩ := halves n lo hi lower upper (by omega)
      obtain ⟨v,k,rest,bk,frame,out⟩ := ih _ (by omega) z transfer a b (c.trans bound) rfl
      have carry := Nat.size_le_size shrink
      have divide := half_size pos
      have guard := h.gap
      have word : bits (m 86) ≤ _ := guard ▸ (cast_bits_le (by omega : hi-lo-1 ≤ 3^n)).trans
        (space (3^n) (by simp))
      have run := Steps.whileMore (r := (86:Reg)) (m := m) (by change 0 < m 86; omega) room word step rest
      exact ⟨v,_,run,by rw [← eqn]; omega,keep.trans frame,out⟩

private def startRoot : Ops := [.const 84 0,.add 85 83 5,.sub 86 85 3]
private def heightExponent : Ops := [.const 81 3,.mul 81 81 8]

theorem intensity_path {w : Window} (n : ℕ) (m : Memory) (room : 256 < w.hi) (space : IntensityFits w n)
    (dim : m 6 = n) (height : m 8 = h n) (zero : m 5 = 0) (one : m 3 = 1) (two : m 4 = 2) :
    ∃ u j, Steps w intensity m u j ∧ j ≤ 200*(n+h n+1) ∧
      SameOutside intensityCells m u ∧ u 83 = (3^n : ℕ) ∧ u 85 = N n := by
  have lit (i : ℕ) (le : i ≤ 256) : bits (i:ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (le.trans room.le)).trans (by simp [Window.env]; omega)
  have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1:ℤ) ≤ _ := lit 1 (by decide)
  have w3 : bits (3:ℤ) ≤ _ := lit 3 (by decide)
  have keep {u} (fr : SameOutside intensityCells m u) :
      u 6 = n ∧ u 5 = 0 ∧ u 4 = 2 ∧ u 3 = 1 ∧ u 8 = h n :=
    ⟨(fr _ (by decide)).trans dim,(fr _ (by decide)).trans zero,(fr _ (by decide)).trans two,
      (fr _ (by decide)).trans one,(fr _ (by decide)).trans height⟩
  have wn := space n (by simp)
  obtain ⟨a,j1,p1,b1,f1,res1⟩ := powerCall_path (.lit 9) (.reg 6) 81 9 n m room
    (by change (6:Reg) ≠ 40; decide) (by decide) zero two rfl dim (lit 9 (by decide)) wn (space (9^n) (by simp))
  have fa : SameOutside intensityCells m a := f1.mono (by decide)
  obtain ⟨b,j2,p2,b2,f2,res2⟩ := powerCall_path (.lit 2) (.reg 6) 82 2 n a room
    (by change (6:Reg) ≠ 40; decide) (by decide) (keep fa).2.1 (keep fa).2.2.1 rfl (keep fa).1
    (lit 2 (by decide)) wn (space (2^n) (by simp))
  have fb : SameOutside intensityCells m b := fa.trans (f2.mono (by decide))
  obtain ⟨c,j3,p3,b3,f3,res3⟩ := powerCall_path (.lit 3) (.reg 6) 83 3 n b room
    (by change (6:Reg) ≠ 40; decide) (by decide) (keep fb).2.1 (keep fb).2.2.1 rfl (keep fb).1
    (lit 3 (by decide)) wn (space (3^n) (by simp))
  have fc : SameOutside intensityCells m c := fb.trans (f3.mono (by decide))
  have c81 : c 81 = (9^n : ℕ) := (f3 _ (by decide)).trans ((f2 _ (by decide)).trans res1)
  have c82 : c 82 = (2^n : ℕ) := (f3 _ (by decide)).trans res2
  have c83 : c 83 = (3^n : ℕ) := res3
  let d := evalBlock startRoot c
  have wp : bits ((3:ℤ)^n) ≤ _ := space (3^n) (by simp)
  have c0 := (keep fc).2.1; have c1 := (keep fc).2.2.2.1
  have init := Steps.block (w := w) (m := c) startRoot (by
    simp [startRoot,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,c83,c0,c1,w0,w1,wp]; omega)
  have fd : SameOutside ({84,85,86}:Finset ℕ) c d := evalBlock_frame (ops := startRoot) (by
    simp [startRoot,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have fp : 0 < 3^n := pow_pos (by decide) _
  have start : Bracket n 0 (3^n) d := by
    refine ⟨?_,?_,?_,(fd _ (by decide)).trans c81,(fd _ (by decide)).trans c82,
      (fd _ (by decide)).trans c0,(fd _ (by decide)).trans c1,(fd _ (by decide)).trans (keep fc).2.2.1⟩
    all_goals simp [d,startRoot,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,c83,c0,c1,
      Nat.cast_sub fp] <;> omega
  obtain ⟨e,j4,p4,b4,f4,res4⟩ := bisect_path d start room space (k_pos n) (k_le_three_pow n) le_rfl
  have fe : SameOutside intensityCells m e := (fc.trans (fd.mono (by decide))).trans (f4.mono (by decide))
  have e83 := (f4 83 (by decide)).trans ((fd 83 (by decide)).trans c83)
  let f := evalBlock heightExponent e
  have wh : addressBits (h n) ≤ _ := space (h n) (by simp)
  have hh := (keep fe).2.2.2.2
  have expRun := Steps.block (w := w) (m := e) heightExponent (by
    simp [heightExponent,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,hh,w3,wh]; omega)
  have fx : SameOutside ({81}:Finset ℕ) e f := evalBlock_frame (ops := heightExponent) (by
    simp [heightExponent,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have ff : SameOutside intensityCells m f := fe.trans (fx.mono (by decide))
  have f81 : f 81 = ((3*h n : ℕ) : ℤ) := by simp [f,heightExponent,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hh]
  obtain ⟨g,j5,p5,b5,f5,res5⟩ := powerCall_path (.lit 2) (.reg 81) 81 2 (3*h n) f room
    (by change (81:Reg) ≠ 40; decide) (by decide) (keep ff).2.1 (keep ff).2.2.1 rfl f81
    (lit 2 (by decide)) (space _ (by simp)) (space (2^(3*h n)) (by simp))
  have fg : SameOutside intensityCells m g := ff.trans (f5.mono (by decide))
  have g85 : g 85 = k n := (f5 _ (by decide)).trans ((fx _ (by decide)).trans res4)
  have g81 : g 81 = (2^(3*h n) : ℕ) := res5
  have wq : addressBits (k n) ≤ _ := (cast_bits_le (k_le_three_pow n)).trans (space (3^n) (by simp))
  have wy : bits ((2:ℤ)^(3*h n)) ≤ _ := space (2^(3*h n)) (by simp)
  let u := g.update 85 (N n : ℕ)
  have last : Steps w (.atom (.mul 85 85 81)) g u 1 := by
    simpa [u,N,Named.Op.lower,bank,Op.eval,g85,g81,mul_comm] using
      (Steps.atom (w := w) (m := g) (.mul 85 85 81) (by intro d; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,g85,g81,wq,wy]; omega))
  have fin := (f5 83 (by decide)).trans ((fx 83 (by decide)).trans e83)
  refine ⟨u,_,p1.seq (p2.seq (p3.seq (init.seq (p4.seq (expRun.seq (p5.seq (last.seq (Steps.skip w u)))))))),
    ?_,fg.update (a := 85) (by decide) _,by simpa [u,Finsupp.update_apply] using fin,by simp [u]⟩
  have bN := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have bH := Nat.size_le.mpr (Nat.lt_two_pow_self (n := 3*h n))
  have power := Implementation.addressBits_pow_le 3 n
  rw [show addressBits 3 = 2 by decide] at power
  have gapSize := Nat.size_le_size (Nat.sub_le (3^n) 1)
  change (3^n).size ≤ n*2+1 at power
  simp only [Nat.sub_zero] at b4
  change j1+(j2+(j3+(3+(j4+(2+(j5+(1+0))))))) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.Prime.Prepare
