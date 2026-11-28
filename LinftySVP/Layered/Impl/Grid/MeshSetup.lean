import LinftySVP.Layered.Impl.Grid.MeshRange
import LinftySVP.Layered.Impl.Grid.Headers

namespace LinftySVP.Layered.Main.Impl.Grid.MeshSetup
open Algorithm Structured Model Kit FasterSVP.GDD26
open ReduceBasis (addressWidth)
set_option maxHeartbeats 1000000

def common (n p L : ℕ) (ell : ℚ) := 6*p*L*ell.den*n^10
def writes := Finset.Icc 150 167

structure Entry (n p L i pa ea : ℕ) (ell : ℚ) (m : Memory) : Prop where
  one : m 9=1
  zero : m 10=0
  dim : m 178=n
  square : m 179=(n*n:ℕ)
  modulus : m 182=pa
  scale : m 184=ea
  commonDen : m 159=L
  index : m 92=i
  primeWord : m pa=p
  scaleNum : m ea=ell.num
  scaleDen : m (ea+1)=ell.den

private theorem addr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
private theorem natural_bounds {n p L B : ℕ} {ell : ℚ} (hn : 0<n) (hp : 0<p) (hL : 0<L)
    (width : (common n p L ell).size ≤ B) :
    ∀ k ∈ [n,n*n,n*(n*n),n*(n*n)+1,L,p,L*p,L*p*6,L*p*6*ell.den,
      (n*n)*(n*n),((n*n)*(n*n))*((n*n)*(n*n)),n^10,ell.den], k.size ≤ B := by
  let z := L*p*6*ell.den
  have lim : z*n^10 = common n p L ell := by unfold z common; ring
  have zle : z ≤ common n p L ell := lim ▸ Nat.le_mul_of_pos_right z (pow_pos hn 10)
  have m : n^10 ≤ common n p L ell := lim ▸ Nat.le_mul_of_pos_left _ (by (dsimp [z]; positivity))
  have six : 6*n^10 ≤ common n p L ell := by
    have ee := ell.den_pos
    have u : 6 ≤ z := by
      unfold z
      exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hL hp)).trans (Nat.le_mul_of_pos_right _ ee)
    exact lim ▸ Nat.mul_le_mul_right _ u
  have p2 := Nat.pow_le_pow_right hn (by decide : 2 ≤ 10)
  have p3 := Nat.pow_le_pow_right hn (by decide : 3 ≤ 10)
  have p4 := Nat.pow_le_pow_right hn (by decide : 4 ≤ 10)
  have p8 := Nat.pow_le_pow_right hn (by decide : 8 ≤ 10)
  have p1 := Nat.le_self_pow (by decide : 10≠0) n
  have n10 := Nat.one_le_pow 10 n hn
  have pre6 : L*p*6 ≤ z := Nat.le_mul_of_pos_right _ ell.den_pos
  have pre : L*p ≤ L*p*6 := Nat.le_mul_of_pos_right _ (by decide)
  have l := Nat.le_mul_of_pos_right L hp
  have hp_le := Nat.le_mul_of_pos_left p hL
  have d : ell.den ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
  intro k hk
  apply (Nat.size_le_size (m := k) (n := common n p L ell) ?_).trans width
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p1.trans m
  · simpa only [pow_two] using p2.trans m
  · exact (show n*(n*n)=n^3 by ring).trans_le (p3.trans m)
  · rw [show n*(n*n)=n^3 by ring]; omega
  · exact l.trans (pre.trans (pre6.trans zle))
  · exact hp_le.trans (pre.trans (pre6.trans zle))
  · exact pre.trans (pre6.trans zle)
  · exact pre6.trans zle
  · exact zle
  · exact (show n*n*(n*n)=n^4 by ring).trans_le (p4.trans m)
  · exact (show n*n*(n*n)*(n*n*(n*n))=n^8 by ring).trans_le (p8.trans m)
  · exact m
  · exact d.trans zle

private theorem values {n p L i pa ea : ℕ} {ell : ℚ} {m : Memory} (e : Entry n p L i pa ea ell m)
    (pe : 256 < pa) (se : 256 < ea) (hp : 0 < ell) :
    MeshPass.WidthState (evalBlock MeshPass.setupWidths m) (Mesh.firstNum n ell) (Mesh.firstDen n ell)
      (common n p L ell) (i+1) := by
  obtain ⟨one,zero,dim,sq,prime,scale,den,index,raw,num,frac⟩ := e
  have ed : ((ea:ℤ)+1).toNat=ea+1 := by omega
  have pure (j : ℕ) (hj : j ≤ 256) : pa ≠ j := by omega
  have loc (j : ℕ) (hj : j ≤ 256) : ea+1 ≠ j := by omega
  have mag := Int.natAbs_of_nonneg (Rat.num_pos.mpr hp).le
  constructor
  all_goals simp (disch := omega) [MeshPass.setupWidths,evalBlock,Named.Op.lower,addr,Op.eval,
    Finsupp.update_apply,ite_eq_right,one,zero,dim,sq,prime,scale,den,index,raw,num,frac,
    ed,pure,loc,Mesh.firstNum,Mesh.firstDen,common,mag,abs_of_pos (Rat.num_pos.mpr hp)] <;> ring
  all_goals simp

theorem run {w : Window} {B n p L i pa ea : ℕ} {ell : ℚ} {m : Memory} (e : Entry n p L i pa ea ell m)
    (pa0 : 256 < pa) (ea0 : 256 < ea) (pcap : pa < w.hi) (ecap : ea+1 < w.hi)
    (hn : 0<n) (hp : 0<p) (hL : 0<L) (he : 0<ell)
    (T : 5 ≤ B) (fit : B ≤ (w.env 0).width) (iw : i.size ≤ B)
    (ew : ell.num.natAbs.size ≤ B) (limit : (common n p L ell).size ≤ B) :
    let u := evalBlock MeshPass.setupWidths m
    Gamma.Charge.Steps w B (block MeshPass.setupWidths) m u MeshPass.setupWidths.length ∧
      SameOutside writes m u ∧ MeshPass.WidthState u (Mesh.firstNum n ell) (Mesh.firstDen n ell)
        (common n p L ell) (i+1) := by
  have hardware := values e pa0 ea0 he
  obtain ⟨one,zero,dim,sq,prime,scale,den,index,raw,num,frac⟩ := e
  have cap := natural_bounds hn hp hL limit
  have term (j : ℕ) (hj : j ∈ [n,n*n,n*(n*n),n*(n*n)+1,L,p,L*p,L*p*6,L*p*6*ell.den,
      (n*n)*(n*n),((n*n)*(n*n))*((n*n)*(n*n)),n^10,ell.den]) : bits (j:ℤ) ≤ B := cap _ hj
  have C := term (n*n) (by simp)
  have D := term (n*(n*n)) (by simp)
  have E := term (n*(n*n)+1) (by simp)
  have J := term L (by simp)
  have P := term p (by simp)
  have LP := term (L*p) (by simp)
  have LP6 := term (L*p*6) (by simp)
  have LP6D := term (L*p*6*ell.den) (by simp)
  have N4 := term ((n*n)*(n*n)) (by simp)
  have N8 := term (((n*n)*(n*n))*((n*n)*(n*n))) (by simp)
  have N10 := term (n^10) (by simp)
  have DE := term ell.den (by simp)
  have n10 : (((n:ℤ)*n)*(n*n))*((n*n)*(n*n))*(n*n)=(n:ℤ)^10 := by ring
  have nW : addressBits n ≤ B := term n (by simp)
  have lW : addressBits L ≤ B := J
  have pW : addressBits p ≤ B := P
  have denW : addressBits ell.den ≤ B := DE
  have dW : bits ell.num ≤ B := ew
  have W : addressBits i ≤ B := iw
  have eaW : addressBits ea ≤ (w.env 0).width := addressWidth (by omega)
  have paW : addressBits pa ≤ (w.env 0).width := addressWidth (by omega)
  have nextW : bits ((ea:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth (by omega)
  have pure (j : ℕ) (hj : j ≤ 256) : pa ≠ j := by omega
  have loc (j : ℕ) (hj : j ≤ 256) : ea+1 ≠ j := by omega
  have w1 : bits 1 ≤ B := by change 1 ≤ B; omega
  have w6 : bits 6 ≤ B := by change 3 ≤ B; omega
  have w19 : bits 19 ≤ B := T
  have w20 : bits 20 ≤ B := T
  push_cast at C D E LP LP6 LP6D N4 N8 N10
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_, evalBlock_frame ?_, hardware⟩
  · simp (disch := omega) [MeshPass.setupWidths,safeBlock,safeOp,Named.Op.lower,addr,Op.instruction,
      Op.eval,operands,memoryAddresses,Finsupp.update_apply,ite_eq_right,one,zero,dim,sq,prime,scale,den,
      index,raw,num,frac,(by omega),pure,loc,n10,show bits 0=0 from rfl] <;> omega
  · simp (disch := omega) [MeshPass.setupWidths,Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,
      Named.Op.lower,addr,Op.instruction,Op.eval,Finsupp.update_apply,ite_eq_right,one,zero,dim,sq,
      prime,scale,den,index,raw,num,frac,(by omega),pure,loc,n10] <;> omega
  · simp [MeshPass.setupWidths,writes,writesIn,Named.Op.lower,addr,Op.writeAddress]

end LinftySVP.Layered.Main.Impl.Grid.MeshSetup
