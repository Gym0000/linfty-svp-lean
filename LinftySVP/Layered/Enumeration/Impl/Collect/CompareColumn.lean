import LinftySVP.Layered.Enumeration.Impl.Collect.Norm

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open scoped Classical BigOperators
open private Candidate.IntegerPreimage.counted Candidate.IntegerPreimage.times_power
  from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

def ColumnWords (m : Memory) {n : ℕ} (b stride : ℕ) (x : Vec n) : Prop :=
  ∀ i : Fin n, m (b+i.val*stride) = (x i).num ∧ m (b+i.val*stride+1) = (x i).den

def ColumnWidth (T : ℕ) {n : ℕ} (x : Vec n) : Prop :=
  ∀ i, bits (x i).num ≤ T ∧ bits ((x i).den : ℤ) ≤ T

private def energy (x y : ℚ) : ℤ :=
  let nu := x.num-y.num
  let de := (x.den : ℤ)-y.den
  nu*nu+de*de

private theorem energy_nonneg (x y : ℚ) : 0 ≤ energy x y :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem energy_eq_zero (x y : ℚ) : energy x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [energy]⟩
  unfold energy at h; dsimp only at h
  have a : x.num-y.num = 0 := by nlinarith
  have b : (x.den : ℤ)-y.den = 0 := by nlinarith
  rw [← Rat.num_div_den x,← Rat.num_div_den y,show x.num = y.num by omega,show x.den = y.den by omega]

private def mismatch {n : ℕ} (x y : Vec n) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, if h : j < n then energy (x ⟨j,h⟩) (y ⟨j,h⟩) else 0

private theorem mismatch_pos {n : ℕ} (x y : Vec n) :
    0 < mismatch x y n ↔ x ≠ y := by
  refine ⟨by rintro h rfl; simp [mismatch,energy] at h, fun ne => ?_⟩
  obtain ⟨i,h⟩ : ∃ i : Fin n, x i ≠ y i := by by_contra! h; exact ne (funext h)
  exact Finset.sum_pos' (fun j hj => by simp [dite_eq_left (Finset.mem_range.mp hj),energy_nonneg])
    ⟨i.val,Finset.mem_range.mpr i.isLt,by
      rw [dite_eq_left i.isLt]
      exact lt_of_le_of_ne (energy_nonneg ..) (Ne.symm fun hz => h ((energy_eq_zero ..).mp hz))⟩

private theorem diffAbs {x y : ℤ} {T : ℕ} (hw : bits x ≤ T) (hv : bits y ≤ T) :
    (x-y).natAbs ≤ 2^(T+1) := by
  rw [pow_succ]
  have hx := (Nat.size_le.mp hw).le; have hy := (Nat.size_le.mp hv).le
  have := Int.natAbs_sub_le x y; omega

private theorem diffSquare {x y : ℤ} {T : ℕ} (hw : bits x ≤ T) (hv : bits y ≤ T) :
    ((x-y)*(x-y)).natAbs ≤ 2^(2*(T+1)) := by
  rw [Int.natAbs_mul,two_mul,pow_add]; exact Nat.mul_le_mul (diffAbs hw hv) (diffAbs hw hv)

private theorem mismatch_size {n T : ℕ} {x y : Vec n} (xb : ColumnWidth T x) (yb : ColumnWidth T y)
    {i : ℕ} (hi : i ≤ n) :
    (mismatch x y i).natAbs ≤ 2^(2*(T+1)+1+n) := by
  let k := 2*(T+1)
  have each (j : ℕ) :
      (if h : j < n then energy (x ⟨j,h⟩) (y ⟨j,h⟩) else 0) ≤ ((2^(k+1) : ℕ) : ℤ) := by
    by_cases h : j < n
    · rw [dite_eq_left h,pow_succ,Int.natCast_mul]
      let t : Fin n := ⟨j,h⟩
      have dn := Int.ofNat_le.mpr (diffSquare (xb t).1 (yb t).1)
      have dd := Int.ofNat_le.mpr (diffSquare (xb t).2 (yb t).2)
      rw [Int.natCast_natAbs,abs_of_nonneg (mul_self_nonneg _)] at dn dd
      dsimp only [k,energy,t] at dn dd ⊢; push_cast at dn dd ⊢; linarith
    · rw [dite_eq_right h]; exact Int.natCast_nonneg _
  have nonneg : 0 ≤ mismatch x y i := Finset.sum_nonneg fun j _ => by split <;> [exact energy_nonneg ..; exact le_rfl]
  have cap : mismatch x y i ≤ ((i*2^(k+1) : ℕ) : ℤ) :=
    (Finset.sum_le_sum fun j _ => each j).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Int.natCast_mul])
  have sz : (mismatch x y i).natAbs ≤ i*2^(k+1) := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs,abs_of_nonneg nonneg])
  exact sz.trans ((Nat.mul_le_mul_right _ hi).trans (Candidate.IntegerPreimage.times_power _ _))

def compareWrites : Finset ℕ := Finset.Ico 130 137 ∪ {256}

private def CompareState (a : Input) (x y : Vec a.n) (b c : ℕ)
    (m : Memory) (i : ℕ) (u : Memory) : Prop :=
  SameOutside compareWrites m u ∧ u 130 = mismatch x y i ∧ u 131 = ((a.n-i : ℕ) : ℤ) ∧
    u 132 = ((b+i*(2*a.n) : ℕ) : ℤ) ∧ u 133 = ((c+i*2 : ℕ) : ℤ)

private theorem columnItem_path {p : Prices} {a : Input} {x y : Vec a.n} {m u : Memory}
    {b c i : ℕ} (state : CompareState a x y b c m i u) (li : i < a.n)
    (lo : 257 < b ∧ 257 < c) (hi : b+a.n*(2*a.n) ≤ (p.window a).hi ∧ c+2*a.n ≤ (p.window a).hi)
    (one : m 4 = 1) (two : m 6 = 2) (stride : m 114 = (2*a.n : ℕ))
    (left : ColumnWords m b (2*a.n) x) (right : ColumnWords m c 2 y)
    (xw : ColumnWidth (payloadBits a) x) (yw : ColumnWidth (payloadBits a) y) :
    Path (p.window a) compareWrites (block columnItem) u 15 (CompareState a x y b c m (i+1)) := by
  let k : Fin a.n := ⟨i,li⟩
  let src := b+i*(2*a.n); let dst := c+i*2
  obtain ⟨f,acc,count,r132,r133⟩ := state
  have s132 : u 132 = src := r132
  have s133 : u 133 = dst := r133
  have h : i*(2*a.n)+2 ≤ a.n*(2*a.n) := by
    have e := Nat.mul_le_mul_right (2*a.n) (show i+1 ≤ a.n by omega)
    rw [Nat.add_mul,Nat.one_mul] at e; have := a.valid.1; omega
  obtain ⟨hl,hr⟩ := hi
  have hiSrc : src+1 < (p.window a).hi := by dsimp [src]; omega
  have hiDst : dst+1 < (p.window a).hi := by dsimp [dst]; omega
  have loSrc : 257 < src := by dsimp [src]; omega
  have loDst : 257 < dst := by dsimp [dst]; omega
  have r4 := (f 4 (by decide)).trans one
  have r6 := (f 6 (by decide)).trans two
  have r114 := (f 114 (by decide)).trans stride
  have rL : u src = (x k).num := (f src (by simp [compareWrites]; omega)).trans (left k).1
  have rL1 : u (src+1) = (x k).den := (f _ (by simp [compareWrites]; omega)).trans (left k).2
  have rR : u dst = (y k).num := (f dst (by simp [compareWrites]; omega)).trans (right k).1
  have rR1 : u (dst+1) = (y k).den := (f _ (by simp [compareWrites]; omega)).trans (right k).2
  have addressL : ((src : ℤ)+1).toNat = src+1 := by omega
  have addressR : ((dst : ℤ)+1).toNat = dst+1 := by omega
  have stepL : (↑src : ℤ)+↑(2*a.n) = (↑(b+(i+1)*(2*a.n)) : ℤ) := by dsimp [src]; ring
  have stepR : (↑dst : ℤ)+2 = (↑(c+(i+1)*2) : ℤ) := by dsimp [dst]; ring
  have num := xw k; have den := yw k; have bw := payload_width p a
  have numL := num.1.trans (show payloadBits a ≤ ((p.window a).env 0).width by omega)
  have numR := den.1.trans (show payloadBits a ≤ ((p.window a).env 0).width by omega)
  have denL := num.2.trans (show payloadBits a ≤ ((p.window a).env 0).width by omega)
  have denR := den.2.trans (show payloadBits a ≤ ((p.window a).env 0).width by omega)
  have numD := bits_of_natAbs (w := p.window a) (diffAbs num.1 den.1) (by omega)
  have denD := bits_of_natAbs (w := p.window a) (diffAbs num.2 den.2) (by omega)
  have numS := bits_of_natAbs (w := p.window a) (diffSquare num.1 den.1) (by omega)
  have denS := bits_of_natAbs (w := p.window a) (diffSquare num.2 den.2) (by omega)
  have accW := bits_of_natAbs (w := p.window a) (mismatch_size xw yw li.le) (by omega)
  have accN : bits (mismatch x y i+((x k).num-(y k).num)*((x k).num-(y k).num)) ≤ ((p.window a).env 0).width := by
    have hb := Int.natAbs_add_le (mismatch x y i) (((x k).num-(y k).num)*((x k).num-(y k).num))
    have := mismatch_size xw yw li.le; have := diffSquare num.1 den.1
    have : 2^(2*(payloadBits a+1)) ≤ 2^(2*(payloadBits a+1)+1+a.n) := Nat.pow_le_pow_right (by decide) (by omega)
    exact bits_of_natAbs (E := 2*(payloadBits a+1)+1+a.n+1) (by rw [pow_succ]; omega) (by omega)
  have total : mismatch x y (i+1) = mismatch x y i + energy (x k) (y k) := by
    simp only [mismatch,Finset.sum_range_succ,dite_eq_left li,k]
  have n130 : src+1 ≠ 130 := by omega
  have n135 : src+1 ≠ 135 := by omega
  have n136 : src+1 ≠ 136 := by omega
  have d130 : dst+1 ≠ 130 := by omega
  have d135 : dst+1 ≠ 135 := by omega
  have d136 : dst+1 ≠ 136 := by omega
  have d136' : dst ≠ 135 := by omega
  have safe : safeBlock (p.window a) columnItem u := by
    collect_eval [columnItem,s132,s133,r4,r6,r114,rL,rR,rL1,rR1,addressL,addressR,
      n130,n135,n136,d130,d135,d136,d136',numL,numR,denL,denR,numD,denD,numS,denS,accW,accN,acc,count]
  have writes : writesIn compareWrites columnItem u := by collect_eval [columnItem,compareWrites]
  refine ⟨_,15,Steps.block _ safe,le_rfl,evalBlock_frame writes,f.trans (evalBlock_frame writes),?_⟩
  collect_eval [columnItem,s132,s133,r4,r6,r114,rL,rR,rL1,rR1,addressL,addressR,
    n130,n135,n136,d130,d135,d136,d136',acc,count,stepL,stepR,(by omega),total,energy]

/-- Scan complete rational pairs along one matrix column and the seed vector. -/
theorem compareColumn_loop {p : Prices} {a : Input} {x y : Vec a.n} {m : Memory} {b c : ℕ}
    (lo : 257 < b ∧ 257 < c) (hi : b+a.n*(2*a.n) ≤ (p.window a).hi ∧ c+2*a.n ≤ (p.window a).hi)
    (one : m 4 = 1) (two : m 6 = 2) (zero : m 5 = 0) (stride : m 114 = (2*a.n : ℕ))
    (dim : m 112 = a.n) (base : m 126 = b) (src : m 116 = c)
    (left : ColumnWords m b (2*a.n) x) (right : ColumnWords m c 2 y)
    (xw : ColumnWidth (payloadBits a) x) (yw : ColumnWidth (payloadBits a) y) :
    Path (p.window a) compareWrites
      (.seq (block columnStart) (.whilePos 131 (block columnItem))) m (18*a.n+7)
      (fun u => (0 < u 130 ↔ x ≠ y) ∧ bits (u 130) ≤ ((p.window a).env 0).width) := by
  obtain ⟨bl,cl⟩ := lo; obtain ⟨bh,ch⟩ := hi
  have ctrl : ctl < (p.window a).hi := by change 256 < _; omega
  have safe : safeBlock (p.window a) columnStart m := by
    collect_eval [columnStart,dim,base,src,zero,(Nat.zero_le _ : bits (0 : ℤ) ≤ ((p.window a).env 0).width)]
  have wr : writesIn compareWrites columnStart m := by collect_eval [columnStart,compareWrites]
  let t := evalBlock columnStart m
  have st : CompareState a x y b c m 0 t := by
    refine ⟨evalBlock_frame wr,?_⟩; collect_eval [t,columnStart,dim,base,src,zero,mismatch]
  have transfer (i : ℕ) (_ : i ≤ a.n) (u : Memory) (h : CompareState a x y b c m i u) :
      CompareState a x y b c m i (u.update ctl 1) := by
    obtain ⟨f,e,n,l,r⟩ := h
    exact ⟨f.update (by decide) _,by simpa [control_eq] using e,by simpa [control_eq] using n,
      by simpa [control_eq] using l,by simpa [control_eq] using r⟩
  obtain ⟨u,k,loop,paid,f,done⟩ := Candidate.IntegerPreimage.counted (r := 131) (K := 15)
    ctrl (by decide : ctl ∈ compareWrites) (show a.n ≤ (p.window a).hi by omega)
    (CompareState a x y b c m) (fun _ _ _ h => h.2.2.1) transfer
    (fun _ li _ st => columnItem_path st li ⟨bl,cl⟩ ⟨bh,ch⟩ one two stride left right xw yw)
    0 (Nat.zero_le _) t st
  have width := payload_width p a
  refine ⟨u,4+k,(Steps.block _ safe).seq loop,by omega,done.1,?_⟩
  change (0 < u 130 ↔ x ≠ y) ∧ bits (u 130) ≤ ((p.window a).env 0).width
  rw [done.2.1]
  exact ⟨mismatch_pos x y,bits_of_natAbs (mismatch_size xw yw le_rfl) (by omega)⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
