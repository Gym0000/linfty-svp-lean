import LinftySVP.Layered.Impl.Grid.Transpose
import LinftySVP.Layered.Impl.Grid.Bounds
import LinftySVP.Layered.Impl.Grid.Singular
import LinftySVP.Layered.Impl.Grid.PrepDraw

namespace LinftySVP.Layered.Main.Impl.Grid.Coefficients
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
open scoped Matrix
open private Bounds.factors Bounds.times_pow Bounds.bit_of_abs from LinftySVP.Layered.Impl.Grid.Bounds

def clearScale {n} (d : GridData n) := Prime.Prepare.denominator d.gamma.basis
def signed {n} (d : GridData n) (hn : 0<n) := Gram.signed (Prime.Prepare.integers d.gamma.basis) hn
def scalar {n} (d : GridData n) (hn : 0<n) := numeratorFactor d (signed d hn)
def divisor {n} (d : GridData n) (hn : 0<n) := positiveDivisor d (signed d hn)
def table {n} (d : GridData n) := let C := Prime.Prepare.integers d.gamma.basis; C*Gram.adj C

private theorem scalar_sizes {n} {d : GridData n} {T : ℕ} (hn : 0<n) (h : Bounds.Inputs d T) :
    let s := signed d hn
    let B := Bounds.budget n T
    bits s ≤ B ∧ d.delta.den.size ≤ B ∧ bits d.delta.num ≤ B ∧ (clearScale d).size ≤ B ∧
      bits (s*d.delta.num) ≤ B ∧ bits (s*s) ≤ B ∧ bits (scalar d hn) ≤ B ∧
      ∀ i j, bits (table d i j) ≤ B ∧ bits (table d i j*scalar d hn) ≤ B := by
  let s := signed d hn
  let F := Bounds.factorBits n T
  let B := Bounds.budget n T
  obtain ⟨scale,_⟩ := Bounds.clear_width h
  obtain ⟨sig,matrix⟩ := Bounds.factors hn h
  obtain ⟨_,ss,ds,cs,_⟩ := Bounds.sizes n T
  have bound (v e : ℕ) (hv : v ≤ 2^e) (he : e ≤ Bounds.coeffBits n T) : v.size ≤ B :=
    (Bounds.bit_of_abs hv).trans (by omega)
  have idx : (n*n)*T ≤ Bounds.coeffBits n T := by unfold Bounds.coeffBits; omega
  have z (i : ℕ) (h : i ≤ F+T) : i ≤ Bounds.coeffBits n T := by unfold F Bounds.coeffBits at *; omega
  have raw := Bounds.times_pow sig h.meshNum
  have sq := Bounds.times_pow sig sig
  have sxf : (scalar d hn).natAbs ≤ 2^(F+T+(n*n)*T) := by
    unfold scalar numeratorFactor
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact Bounds.times_pow raw scale
  refine ⟨(Bounds.bit_of_abs sig).trans ss,bound _ _ h.meshDen (z _ (by omega)),
    bound _ _ h.meshNum (z _ (by omega)),bound _ _ scale idx,?_,?_,?_,?_⟩
  · change (s*d.delta.num).natAbs.size ≤ B
    rw [Int.natAbs_mul]; exact bound _ _ raw (z _ le_rfl)
  · change (s*s).natAbs.size ≤ B
    rw [Int.natAbs_mul]; exact bound _ _ sq (by unfold Bounds.coeffBits; omega)
  · exact bound _ _ sxf (by unfold F Bounds.coeffBits; omega)
  · intro i j
    have cell : (table d i j).natAbs ≤ 2^F := matrix j i
    refine ⟨(Bounds.bit_of_abs cell).trans ss,?_⟩
    change (table d i j * scalar d hn).natAbs.size ≤ _
    rw [Int.natAbs_mul]
    exact bound _ _ (Bounds.times_pow cell sxf) (by unfold F Bounds.coeffBits; omega)

def factorWrites : Finset ℕ := {188,190,191}
private theorem addr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "coef_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,writesIn,evalBlock,
    Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,Machine.move,Named.Op.lower,addr,Op.instruction,
    Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,show bits (0:ℤ)=0 from rfl, *] <;> omega)

theorem factors_run {n T : ℕ} (d : GridData n) (hn : 0<n) (h : Bounds.Inputs d T)
    {w : Window} {m : Memory} (room : 256<w.hi) (fit : Bounds.budget n T ≤ (w.env 0).width)
    (zero : m 175=0) (sc : m 49=clearScale d) (num : m 186=d.delta.num) (den : m 185=d.delta.den)
    (sg : m 189=signed d hn) :
    let u := evalBlock Machine.factors m
    Gamma.Charge.Steps w (Bounds.budget n T) (block Machine.factors) m u 5 ∧ SameOutside factorWrites m u ∧
      u 188=clearScale d ∧ u 190=scalar d hn ∧ u 191=divisor d hn := by
  obtain ⟨a,b,c,e,f,g,_,_⟩ := scalar_sizes hn h
  have bd : addressBits d.delta.den ≤ Bounds.budget n T := b
  have dw : addressBits (clearScale d) ≤ Bounds.budget n T := e
  have sg2 : (signed d hn:ℤ)*(signed d hn)=(↑((signed d hn).natAbs^2):ℤ) := by rw [pow_two,Int.natAbs_mul_self]
  have squareW : bits ((signed d hn)^2) ≤ Bounds.budget n T := by rw [pow_two]; exact g
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_,?_,?_⟩
  · unfold Machine.factors; coef_step
  · unfold Machine.factors; coef_step
  · unfold Machine.factors factorWrites; coef_step
  · unfold Machine.factors; coef_step
  · change _=(signed d hn)*d.delta.num*(clearScale d)
    unfold Machine.factors; coef_step
  · change _=(((signed d hn).natAbs^2*d.delta.den:ℕ):ℤ)
    simp only [Machine.factors,Machine.move,evalBlock,Named.Op.lower,addr,Op.eval,Finsupp.update_apply]
    simp [zero,sc,num,den,sg,sg2]

private theorem matrix_list {n : ℕ} (A : ZMat n) :
    flat A=List.ofFn (fun k : Fin (n*n) => A k.divNat k.modNat) := by
  rw [List.ofFn_mul']
  unfold flat
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change A i j=A (Fin.mkDivMod i j).divNat (Fin.mkDivMod i j).modNat
  rw [Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]

theorem read {n : ℕ} {m : Memory} {p : ℕ} {A : ZMat n} (source : Products.matrixAt m p A) :
    Layout.Read m p (flat A) := by
  rw [matrix_list]
  intro j hj
  let k : Fin (n*n) := ⟨j,by simpa using hj⟩
  have e := source k.divNat k.modNat
  have eq : p+k.divNat.val*n+k.modNat.val=p+j := by
    change p+j/n*n+j%n = p+j
    rw [Nat.add_assoc,Nat.div_add_mod']
  simpa only [eq,List.getElem_ofFn,k] using e

theorem transpose {n T p o : ℕ} {d : GridData n} {w : Window} {m : Memory}
    (hn : 0<n) (nz : d.gamma.basis.det≠0) (h : Bounds.Inputs d T)
    (hi : 256<p) (gap : p+n*n ≤ o) (room : o+n*n+n ≤ w.hi) (fit : Bounds.budget n T ≤ (w.env 0).width)
    (one : m 176=1) (zero : m 175=0) (dim : m 178=n) (factor : m 190=scalar d hn)
    (source : Products.matrixAt m p (table d)) (src : m 45=p) (dst : m 199=o) :
    let f := Gram.form d hn nz
    ∃ u, Gamma.Charge.Steps w (Bounds.budget n T) Machine.coefficients m u ((9*n+10)*n+6) ∧
      SameOutside (Transpose.writes o n) m u ∧ Layout.Read u o (flat f.coeff) ∧ Products.matrixAt u o f.coeff := by
  obtain ⟨_,_,_,_,_,_,val,mat⟩ := scalar_sizes hn h
  obtain ⟨u,path,fr,cells⟩ := Transpose.run (table d) (scalar d hn) hi gap room val fit
    (fun i j => ⟨(mat i j).1,(mat i j).2.trans fit⟩) m ⟨one,zero,dim,factor,source⟩ src dst
  have eq : Products.matrixAt u o (Gram.form d hn nz).coeff := by
    intro i j
    change _=scalar d hn * table d j i
    exact (cells i j).trans (mul_comm _ _)
  exact ⟨u,path,fr,read eq,eq⟩

end LinftySVP.Layered.Main.Impl.Grid.Coefficients
