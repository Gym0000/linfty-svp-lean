import LinftySVP.Layered.Impl.Leaf.ParameterMath

/-! Radius, padded numerator, and integer proposal radix from the wire's
scale and mesh pairs and the final depth-test products. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Parameters

open Algorithm Structured Model Kit ReduceBasis

set_option maxHeartbeats 1200000

private def padOps : Ops :=
  [.const 120 8,.const 121 1,.mul 122 27 27,.mul 122 122 27,.add 123 27 121,
   .mul 122 120 122,.mul 122 122 123,.mul 122 122 83,.add 124 82 122]
private def halfOps : Ops :=
  [.mul 20 67 124,.mul 20 20 49,.mul 21 83 68,.mul 21 21 48]
private def radixOps : Ops := [.const 44 0,.add 47 66 44,.add 46 66 66]
private def radiusOps : Ops := [.mul 20 67 82,.mul 21 68 83]
private def radiusSave : Ops := [.const 44 0,.add 57 10 44,.add 58 11 44]

def padCode : Text := block padOps
def halfCode : Text := .seq (block halfOps) (.seq ceilCode (block radixOps))
def radiusCode : Text := .seq (block radiusOps) (.seq Normalize.code (block radiusSave))

def padWrites : Finset ℕ := Finset.Icc 120 124
def halfWrites : Finset ℕ := {20,21,44,46,47} ∪ ceilWrites
def radiusWrites : Finset ℕ := Normalize.writes ∪ {44,57,58}

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "box_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    padOps,halfOps,radixOps,radiusOps,radiusSave,evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,bankAddr,Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,
    Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,Finset.mem_Icc,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

theorem pad_path {w : Window} {m : Memory} {n j B : ℕ}
    (dim : m 27 = n) (alpha : m 82 = widthNum n j) (beta : m 83 = widthDen n j)
    (dimW : bits (n : ℤ) ≤ B) (aW : bits (widthNum n j : ℤ) ≤ B) (bW : bits (widthDen n j : ℤ) ≤ B)
    (room : ctl < w.hi) (fit : 5*B+7 ≤ (w.env 0).width) :
    let u := evalBlock padOps m
    Steps w padCode m u 9 ∧ SameOutside padWrites m u ∧ u 124 = (paddedNum n j : ℕ) ∧
      bits (u 124) ≤ 5*B+7 := by
  have bankRoom : 256 < w.hi := room
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have eight : bits (8 : ℤ) ≤ (w.env 0).width := address_word (by omega : 8 ≤ w.hi)
  have h8 : bits (8 : ℤ) = 4 := by decide
  have sq : bits ((n : ℤ)*n) ≤ 2*B := (Random.bits_mul_le _ _).trans (by omega)
  have cub : bits ((n : ℤ)*n*n) ≤ 3*B := (Random.bits_mul_le _ _).trans (by omega)
  have np : bits ((n : ℤ)+1) ≤ B+2 :=
    Random.bits_add_le _ _ (dimW.trans (by omega)) (by change 1 ≤ B+1; omega)
  have t : bits (8*((n : ℤ)*n*n)) ≤ 3*B+4 := (Random.bits_mul_le _ _).trans (by omega)
  have t' : bits (8*((n : ℤ)*n*n)*((n : ℤ)+1)) ≤ 4*B+6 := (Random.bits_mul_le _ _).trans (by omega)
  have t'' : bits (8*((n : ℤ)*n*n)*((n : ℤ)+1)*(widthDen n j : ℤ)) ≤ 5*B+6 :=
    (Random.bits_mul_le _ _).trans (by omega)
  have endW : bits ((widthNum n j : ℤ)+8*((n : ℤ)*n*n)*((n : ℤ)+1)*(widthDen n j : ℤ)) ≤ 5*B+7 :=
    Random.bits_add_le _ _ (aW.trans (by omega)) t''
  have val : evalBlock padOps m 124 = (paddedNum n j : ℕ) := by
    simp only [paddedNum,padding,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    box_eval
    ring
  refine ⟨Steps.block _ (by box_eval),evalBlock_frame (by unfold padWrites; box_eval),val,?_⟩
  simpa only [padOps,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_true,ite_false,dim,beta,alpha] using endW

private theorem half_pair {w : Window} {m : Memory} {P D : ℕ} {ell delta : ℚ} {B : ℕ}
    (pad : m 124 = P) (base : m 83 = D)
    (e : Rational.Pair m 67 ell) (d : Rational.Pair m 48 delta)
    (ew : Rational.Width ell B) (dw : Rational.Width delta B)
    (pw : bits (P : ℤ) ≤ 5*B+7) (bw : bits (D : ℤ) ≤ B)
    (room : ctl < w.hi) (fit : 7*B+8 ≤ (w.env 0).width) :
    let u := evalBlock halfOps m
    Steps w (block halfOps) m u 4 ∧ SameOutside ({20,21} : Finset ℕ) m u ∧
      u 20 = ell.num*P*delta.den ∧ u 21 = (D : ℤ)*ell.den*delta.num ∧
      bits (u 20) ≤ 7*B+7 ∧ bits (u 21) ≤ 7*B+7 := by
  have bankRoom : 256 < w.hi := room
  obtain ⟨en,ed⟩ := e
  obtain ⟨dn,dd⟩ := d
  change m 68 = _ at ed
  change m 49 = _ at dd
  have hp := Random.bits_mul_le ell.num (P : ℤ)
  have hq := Random.bits_mul_le (D : ℤ) (ell.den : ℤ)
  have u := Random.bits_mul_le (ell.num*P) (delta.den : ℤ)
  have v := Random.bits_mul_le ((D : ℤ)*ell.den) delta.num
  obtain ⟨we,wdE⟩ := ew
  obtain ⟨wd,wdD⟩ := dw
  refine ⟨Steps.block _ (by box_eval),evalBlock_frame (by box_eval),?_,?_,?_,?_⟩ <;> box_eval

private theorem radix_path {w : Window} {m : Memory} {b : ℤ}
    (value : m 66 = b) (wb : bits b ≤ (w.env 0).width) (room : ctl < w.hi) :
    let u := evalBlock radixOps m
    Steps w (block radixOps) m u 3 ∧ SameOutside {44,46,47} m u ∧ u 47 = b ∧ u 46 = 2*b := by
  have bankRoom : 256 < w.hi := room
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have twice : b+b=2*b := by ring
  refine ⟨Steps.block _ (by box_eval),evalBlock_frame (by box_eval),?_,?_⟩ <;> box_eval

theorem half_path {w : Window} {m : Memory} {n B : ℕ} (d : GridData n)
    (pad : m 124 = paddedNum n (treeDepth n)) (base : m 83 = widthDen n (treeDepth n))
    (e : Rational.Pair m 67 d.ell) (p : Rational.Pair m 48 d.delta)
    (ew : Rational.Width d.ell B) (pw : Rational.Width d.delta B)
    (padW : bits (paddedNum n (treeDepth n) : ℤ) ≤ 5*B+7)
    (baseW : bits (widthDen n (treeDepth n) : ℤ) ≤ B)
    (hn : 0 < n) (hp : 0 < d.delta)
    (room : ctl < w.hi) (fit : 7*B+8 ≤ (w.env 0).width) :
    ∃ u, Steps w halfCode m u 11 ∧ SameOutside halfWrites m u ∧
      u 47 = halfSide d ∧ u 46 = 2*halfSide d ∧ bits (u 47) ≤ 7*B+8 := by
  obtain ⟨f,frame,num,den,wn,wd⟩ := half_pair pad base e p ew pw padW baseW room fit
  have wp : bits (halfNum d) ≤ 7*B+7 := by rw [num] at wn; exact wn
  have wq : bits (halfDen d) ≤ 7*B+7 := by rw [den] at wd; exact wd
  obtain ⟨g,keep,ceil,word⟩ := ceil_path num den (halfDen_pos d hn hp) wp wq room (by omega)
  have eq : ⌈(halfNum d : ℚ)/halfDen d⌉ = halfSide d := by
    unfold halfSide
    rw [half_ratio d hn hp]
  have value := ceil.trans eq
  have bWord : bits (halfSide d) ≤ 7*B+8 := value ▸ word
  obtain ⟨h,frame',ctr,rad⟩ := radix_path value (bWord.trans fit) room
  exact ⟨_,f.seq (g.seq h),((frame.mono (by decide : ({20,21} : Finset ℕ) ⊆ halfWrites)).trans
    (keep.mono (by decide))).trans (frame'.mono (by decide)),ctr,rad,ctr ▸ bWord⟩

private theorem radius_pair {w : Window} {m : Memory} {A D B : ℕ} {ell : ℚ}
    (a : m 82 = A) (b : m 83 = D) (read : Rational.Pair m 67 ell)
    (aw : bits (A : ℤ) ≤ B) (bw : bits (D : ℤ) ≤ B) (ew : Rational.Width ell B)
    (room : ctl < w.hi) (fit : 2*B+1 ≤ (w.env 0).width) :
    let u := evalBlock radiusOps m
    Steps w (block radiusOps) m u 2 ∧ SameOutside {20,21} m u ∧
      u 20 = ell.num*A ∧ u 21 = (ell.den : ℤ)*D ∧
      bits (u 20) ≤ 2*B+1 ∧ bits (u 21) ≤ 2*B+1 := by
  have bankRoom : 256 < w.hi := room
  obtain ⟨hn,hd⟩ := read
  change m 68 = _ at hd
  obtain ⟨nw,dw⟩ := ew
  have num := Random.bits_mul_le ell.num (A : ℤ)
  have den := Random.bits_mul_le (ell.den : ℤ) (D : ℤ)
  refine ⟨Steps.block _ (by box_eval),evalBlock_frame (by box_eval),?_,?_,?_,?_⟩ <;> box_eval

private theorem radius_save {w : Window} {m : Memory} {R : ℚ} {B : ℕ}
    (value : Rational.Pair m 10 R) (word : Rational.Width R B)
    (fit : B ≤ (w.env 0).width) (room : ctl < w.hi) :
    let u := evalBlock radiusSave m
    Steps w (block radiusSave) m u 3 ∧ SameOutside {44,57,58} m u ∧ Rational.Pair u 57 R := by
  have bankRoom : 256 < w.hi := room
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  obtain ⟨p,q⟩ := value
  change m 11 = _ at q
  obtain ⟨wp,wq⟩ := word
  refine ⟨Steps.block _ (by box_eval),evalBlock_frame (by box_eval),⟨?_,?_⟩⟩ <;> box_eval

theorem radius_path {w : Window} {m : Memory} {n B : ℕ} (d : GridData n)
    (a : m 82 = widthNum n (treeDepth n)) (b : m 83 = widthDen n (treeDepth n))
    (read : Rational.Pair m 67 d.ell) (aw : bits (widthNum n (treeDepth n) : ℤ) ≤ B)
    (bw : bits (widthDen n (treeDepth n) : ℤ) ≤ B) (ew : Rational.Width d.ell B)
    (hn : 0 < n) (room : ctl < w.hi) (fit : 2*B+1 ≤ (w.env 0).width) :
    ∃ u k, Steps w radiusCode m u k ∧ k ≤ 42+30*(2*B+1) ∧ SameOutside radiusWrites m u ∧
      Rational.Pair u 57 (radius d) ∧ Rational.Width (radius d) (2*B+1) := by
  obtain ⟨first,keep,p,q,wp,wq⟩ := radius_pair a b read aw bw ew room fit
  obtain ⟨v,k,norm,bound,frame,num,den,wn,wd⟩ :=
    Normalize.run _ _ p q (2*B+1) (p ▸ wp) (q ▸ wq) (by omega) room fit
  have eq : ((d.ell.num*(widthNum n (treeDepth n) : ℤ) : ℤ) : ℚ) /
      ((d.ell.den : ℤ)*(widthDen n (treeDepth n) : ℤ) : ℤ) = radius d := by
    rw [show radius d = _ from width_eq n _ d.ell hn]
    push_cast
    conv_rhs => rw [← Rat.num_div_den d.ell]
    ring
  rw [eq] at num den
  have wd' : Rational.Width (radius d) (2*B+1) := ⟨num ▸ wn,den ▸ wd⟩
  obtain ⟨last,frame',out⟩ := radius_save ⟨num,den⟩ wd' fit room
  exact ⟨_,2+(k+3),first.seq (norm.seq last),by omega,
    ((keep.mono (by decide : ({20,21} : Finset ℕ) ⊆ Normalize.writes)).trans frame).union_trans frame',
    out,wd'⟩

end LinftySVP.Layered.Main.Impl.Leaf.Parameters
