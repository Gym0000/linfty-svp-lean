import LinftySVP.Layered.Impl.Merge.Scalar

/-! Half-open binary search for the least integer satisfying the square-root
comparison. The search never scans a bucket or uses a logical occurrence list. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Intensity
open Algorithm Structured Kit Model Constructors.Expressions
open Machine (Reg)

def contrast (n mid : ℕ) : ℤ := ((9^n : ℕ) : ℤ)-((mid*mid*2^n : ℕ) : ℤ)
private theorem compare (n mid : ℕ) : 0 < contrast n mid ↔ mid < k n := by
  change 0 < (↑(9^n:ℕ):ℤ)-↑(mid*mid*2^n) ↔ _
  rw [sub_pos, Nat.cast_lt]
  rw [show mid*mid*2^n = 2^n*mid^2 by ring]
  constructor
  · intro lt
    by_contra h
    exact lt.not_ge ((k_spec n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_not_lt h) _)))
  · exact k_min

abbrev probe : Ops := [.add 91 86 87,.ediv 91 91 14,.mul 92 91 91,.mul 92 92 85,.sub 92 84 92]
abbrev update : Ops := [.sub 90 87 86,.sub 90 90 13]
abbrev choose := Named.Stmt.ifPos (92:Reg) (.atom (Machine.mov 86 91)) (.atom (Machine.mov 87 91))
abbrev search := Machine.chain [block probe,choose,block update]
def touched : Finset ℕ := {86,87,90,91,92,ctl}

structure State (n lo hi : ℕ) (m : Memory) : Prop where
  nine : m 84 = (9^n : ℕ)
  twoPower : m 85 = (2^n : ℕ)
  low : m 86 = lo
  high : m 87 = hi
  flag : m 90 = (hi:ℤ)-lo-1
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2

private theorem b3 (a : Input) : addressBits (3^a.n) ≤ 2*a.n+1 := by
  have h := Implementation.addressBits_pow_le 3 a.n
  rw [show addressBits 3 = 2 by decide] at h; omega

private theorem b9 (a : Input) : addressBits (9^a.n) ≤ 4*a.n+1 := by
  have h := Implementation.addressBits_pow_le 9 a.n
  rw [show addressBits 9 = 4 by decide] at h; omega

private theorem b2 (a : Input) : addressBits (2^a.n) = a.n+1 := Nat.size_pow

private theorem mid_width (a : Input) {x : ℕ} (le : x ≤ 3^a.n) :
    x.size ≤ 2*a.n+1 := (Nat.size_le_size le).trans (b3 a)

private theorem cmp_width (a : Input) {mid : ℕ} (le : mid ≤ 3^a.n) :
    bits (contrast a.n mid) ≤ Scalar.base a := by
  have width : addressBits mid ≤ 2*a.n+1 := mid_width a le
  have sq := Implementation.addressBits_mul_le mid mid
  have prod := Implementation.addressBits_mul_le (mid*mid) (2^a.n)
  rw [b2] at prod
  have q : bits (↑(mid*mid*2^a.n : ℕ) : ℤ) ≤ 5*a.n+4 := by change addressBits (mid*mid*2^a.n) ≤ _; omega
  exact (Random.bits_sub_le _ _ ((b9 a).trans (by omega)) q).trans (by unfold Scalar.base; omega)

private theorem probe_run {w : Window} (a : Input) {lo hi : ℕ} (m : Memory) (s : State a.n lo hi m)
    (lohi : lo < hi) (fit : hi ≤ 3^a.n) (room : 256 < w.hi) (large : 2^5*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock probe m
    Steps w (block probe) m u 5 ∧ SameOutside ({91,92}:Finset ℕ) m u ∧
      u 91 = ((lo+hi)/2 : ℕ) ∧ u 92 = contrast a.n ((lo+hi)/2) := by
  obtain ⟨nine,pow,low,high,flag,zero,one,two⟩ := s
  have safe : safeBlock w probe m := by
    apply Scalar.safe probe m (Scalar.base a) (by simp [probe,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [probe,Scalar.literals,Scalar.loweredOps,Named.Op.lower]) _ room (Scalar.positive _) large
    intro j hj; rw [show Scalar.reads probe = {84,85,86,87,14} by decide] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact nine ▸ (b9 a).trans (by unfold Scalar.base; omega)
    · rw [pow]; change addressBits (2^a.n) ≤ _; rw [b2]; unfold Scalar.base; omega
    · exact low ▸ (mid_width a (lohi.le.trans fit)).trans (by unfold Scalar.base; omega)
    · exact high ▸ (mid_width a fit).trans (by unfold Scalar.base; omega)
    · rw [two]; change 2 ≤ Scalar.base a; unfold Scalar.base; omega
  have wr : writesIn ({91,92}:Finset ℕ) probe m := by simp [probe,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ safe,evalBlock_frame wr,by simp [probe,evalBlock,contrast,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,low,high,nine,pow,two]⟩

private theorem choose_run {w : Window} (m : Memory) (x : ℤ) (lo hi mid : ℕ) (flag : m 92 = x)
    (key : m 91 = mid) (lx : m 86 = lo) (hx : m 87 = hi) (zero : m 12 = 0)
    (room : 256 < w.hi) (xw : bits x ≤ (w.env 0).width) (mw : mid.size ≤ (w.env 0).width) :
    ∃ z j, Steps w choose m z j ∧ j ≤ 4 ∧ SameOutside ({86,87,ctl}:Finset ℕ) m z ∧
      z 86 = (if 0 < x then mid else lo : ℕ) ∧ z 87 = (if 0 < x then hi else mid : ℕ) := by
  have ww : addressBits mid ≤ _ := mw
  have copy (d : Reg) : Steps w (.atom (Machine.mov d 91)) m (m.update d.val mid) 1 := by
    have run := Steps.atom (w := w) (m := m) (Machine.mov d 91) (by simp [Machine.mov,Named.Op.lower]) (by
      simp [Machine.mov,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,zero,key,ww,show bits (0:ℤ)=0 from rfl]; omega)
    simpa [Machine.mov,Named.Op.lower,bank,Op.eval,key,zero] using run
  by_cases yes : 0 < x
  · exact ⟨_,2,Steps.ifTrue (r := (92:Reg)) (by change 0 < m 92; omega) room (flag ▸ xw) (copy 86),by decide,
      (SameOutside.refl _ m).update (by decide) _,by simp [Finsupp.update_apply,yes,hx]⟩
  · exact ⟨_,4,Steps.ifFalse (r := (92:Reg)) (m := m) (by change ¬0 < m 92; omega) room (flag ▸ xw) (copy 87),le_rfl,
      ((SameOutside.refl _ m).update (a := 87) (by decide) _).update (a := ctl) (by decide) 1,
      by simp [Finsupp.update_apply,yes,lx,show ctl = 256 from rfl]⟩

private theorem update_run {w : Window} {m : Memory} (lo hi : ℕ) (low : m 86 = lo) (high : m 87 = hi)
    (one : m 13 = 1) (ordered : lo < hi) (room : 256 < w.hi) (width : hi.size ≤ (w.env 0).width) :
    let u := evalBlock update m
    Steps w (block update) m u 2 ∧ SameOutside ({90}:Finset ℕ) m u ∧ u 90 = (hi:ℤ)-lo-1 := by
  have hw : addressBits hi ≤ _ := width
  have lw : addressBits lo ≤ _ := (Nat.size_le_size ordered.le).trans width
  have gap : bits ((hi:ℤ)-lo) ≤ (w.env 0).width := by
    rw [← Nat.cast_sub ordered.le]; exact (Nat.size_le_size (Nat.sub_le ..)).trans width
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w update m := by
    simp [update,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,low,high,one,hw,lw,gap,wo]; omega
  exact ⟨Steps.block _ safe,evalBlock_frame (by simp [update,writesIn,Named.Op.lower,bank,Op.writeAddress]),
    by simp [update,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,low,high,one]⟩

theorem loop {w : Window} (a : Input) (lo hi : ℕ) (m : Memory) (st : State a.n lo hi m)
    (lower : lo < k a.n) (upper : k a.n ≤ hi) (cap : hi ≤ 3^a.n) (room : 256 < w.hi)
    (space : 2^5*Scalar.base a ≤ (w.env 0).width) :
    ∃ z j, Steps w (.whilePos 90 search) m z j ∧ j ≤ 14*(hi-lo)+3 ∧
      SameOutside touched m z ∧ z 87 = (k a.n : ℕ) := by
  have go (d : ℕ) : ∀ lo hi, hi-lo=d → lo < k a.n → k a.n ≤ hi → hi ≤ 3^a.n →
      ∀ m, State a.n lo hi m → ∃ z j, Steps w (.whilePos 90 search) m z j ∧ j ≤ 14*d+3 ∧
        SameOutside touched m z ∧ z 87 = (k a.n : ℕ) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l u dist low high fit m s
      have bound : ∀ v ≤ u, v.size ≤ (w.env 0).width := fun v le =>
        (mid_width a (le.trans fit)).trans (by unfold Scalar.base at space; omega)
      have test : bits (m 90) ≤ (w.env 0).width := by
        rw [s.flag,show (u:ℤ)-l-1 = (↑(u-l-1):ℤ) by omega]
        exact bound _ (by omega)
      by_cases done : u ≤ l+1
      · have equal : u = k a.n := by omega
        refine ⟨_,3,Steps.whileDone (r := (90:Reg)) (m := m) (by change ¬0 < m 90; rw [s.flag]; omega)
          room test,by omega,(SameOutside.refl _ _).update (by decide) 1,?_⟩
        simpa [Finsupp.update_apply,show ctl=256 from rfl,equal] using s.high
      let t := (l+u)/2
      have lowerT : l < t := by dsimp [t]; omega
      have upperT : t < u := by dsimp [t]; omega
      let v := evalBlock probe m
      obtain ⟨probeRun,fp,mid,flag⟩ := probe_run a m s (by omega) fit room space
      let cmp := contrast a.n t
      obtain ⟨z,j,chosen,jc,fc,zl,zu⟩ := choose_run v cmp l u t flag mid ((fp 86 (by decide)).trans s.low)
        ((fp 87 (by decide)).trans s.high) ((fp 12 (by decide)).trans s.zero) room
        ((cmp_width a (upperT.le.trans fit)).trans (by omega)) (bound _ upperT.le)
      let l' := if 0 < cmp then t else l
      let u' := if 0 < cmp then u else t
      have ord : l' < k a.n ∧ k a.n ≤ u' ∧ u' ≤ u ∧ u'-l' < d := by
        simp only [l',u',cmp,compare]
        split <;> omega
      have before := (fp.mono (show {91,92} ⊆ touched by decide)).trans (fc.mono (show {86,87,ctl} ⊆ touched by decide))
      have one := (before 13 (by decide)).trans s.one
      obtain ⟨up,fu,guard⟩ := update_run (w := w) l' u' zl zu one (ord.1.trans_le ord.2.1) room (bound _ ord.2.2.1)
      let q := (evalBlock update z).update ctl 1
      have keep : SameOutside touched m q := (before.trans (fu.mono (by decide))).update (by decide) 1
      have ql : q 86 = (l':ℤ) := by simpa [q,l',u',show ctl=256 from rfl,Finsupp.update_apply] using (fu 86 (by decide)).trans zl
      have qu : q 87 = (u':ℤ) := by simpa [q,l',u',show ctl=256 from rfl,Finsupp.update_apply] using (fu 87 (by decide)).trans zu
      have st' : State a.n l' u' q := ⟨(keep 84 (by decide)).trans s.nine,(keep 85 (by decide)).trans s.twoPower,
        ql,qu,by simpa [q,show ctl=256 from rfl,Finsupp.update_apply] using guard,
        (keep 12 (by decide)).trans s.zero,(keep 13 (by decide)).trans s.one,(keep 14 (by decide)).trans s.two⟩
      obtain ⟨y,k,rest,kc,fr,out⟩ := ih (u'-l') ord.2.2.2 l' u' rfl ord.1 ord.2.1 (ord.2.2.1.trans fit) q st'
      have tr := Steps.whileMore (r := (90:Reg)) (m := m) (by change 0 < m 90; rw [s.flag]; omega)
        room test (probeRun.seq (chosen.seq (up.seq (Steps.skip w _)))) rest
      exact ⟨_,_,tr,by omega,keep.trans fr,out⟩
  exact go _ lo hi rfl lower upper cap m st

end LinftySVP.Layered.Main.Impl.Merge.Intensity
