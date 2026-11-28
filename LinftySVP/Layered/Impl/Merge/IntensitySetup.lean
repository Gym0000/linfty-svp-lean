import LinftySVP.Layered.Impl.Merge.IntensitySearch
import LinftySVP.Layered.Impl.Merge.Powers

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Intensity
open Algorithm Structured Model Kit Constructors.Expressions

def writes : Finset ℕ := {42,43,83,84,85,86,87,90,91,92,212,213,ctl}
abbrev beginOps : Ops := [.const 86 0,Machine.mov 87 42,.sub 90 87 86,.sub 90 90 13]
abbrev finishOps : Ops := [.mul 90 90 87,.mul 43 89 89,.mul 43 43 90]

private theorem powerSmall (a : Input) (base j : ℕ) (b : base ≤ 9) (jle : j ≤ a.n) :
    (base^j).size ≤ Scalar.base a := by
  have lim : addressBits base ≤ 4 := (Nat.size_le_size b).trans (by decide : (9:ℕ).size ≤ 4)
  have pw := Implementation.addressBits_pow_le base j
  have step := Nat.mul_le_mul jle lim
  change addressBits (base^j) ≤ _
  unfold Scalar.base; omega

private theorem start {w : Window} (a : Input) (m : Memory) (nine : m 84 = (9^a.n : ℕ))
    (power : m 85 = (2^a.n : ℕ)) (cap : m 42 = (3^a.n : ℕ)) (one : m 13 = 1) (zero : m 12 = 0)
    (two : m 14 = 2) (reg : 256 < w.hi) (size : 2^4*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock beginOps m
    Steps w (block beginOps) m u 4 ∧ SameOutside touched m u ∧ State a.n 0 (3^a.n) u := by
  have safe : safeBlock w beginOps m := by
    apply Scalar.safe beginOps m (Scalar.base a) (by simp [beginOps,Machine.mov,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [beginOps,Machine.mov,Scalar.literals,Scalar.loweredOps,Named.Op.lower,show bits (0:ℤ)=0 from rfl])
      _ reg (Scalar.positive _) size
    intro i hi; rw [show Scalar.reads beginOps = {42,12,13} by decide] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact cap ▸ powerSmall a 3 a.n (by decide) le_rfl
    · rw [zero]; exact Nat.zero_le _
    · rw [one]; exact Scalar.positive a
  have written : writesIn touched beginOps m := by simp [beginOps,Machine.mov,writesIn,touched,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame written,?_⟩
  constructor <;> simp [beginOps,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nine,power,cap,one,zero,two]

private theorem finish {w : Window} (a : Input) (m : Memory)
    (cube : m 90 = ((2^h a.n)^3 : ℕ)) (height : m 89 = (2^h a.n : ℕ)) (root : m 87 = (k a.n : ℕ))
    (reg : 256 < w.hi) (width : 2^3*Scalar.base a ≤ (w.env 0).width) :
    let z := evalBlock finishOps m
    Steps w (block finishOps) m z 3 ∧ SameOutside ({43,90}:Finset ℕ) m z ∧
      z 90 = (N a.n : ℕ) ∧ z 43 = (Lcap a.n : ℕ) := by
  let n := a.n
  have h1 : 0 < (2^h n : ℕ) := by positivity
  have eqn : (2^h n)^3*k n = N n := by unfold N; rw [←pow_mul,Nat.mul_comm (h n)]
  have res := Scalar.threshold a
  have ws := Implementation.ClosureThreshold.widths a.n a.S
  have bw : addressBits ((2^h n)^3) ≤ Scalar.base a :=
    (Nat.size_le_size ((Nat.le_mul_of_pos_right _ (k_pos n)).trans eqn.le)).trans (ws.intensity.trans (by omega))
  have hw : addressBits (2^h n) ≤ Scalar.base a :=
    (Nat.size_le_size (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans bw
  have safe : safeBlock w finishOps m := by
    apply Scalar.safe finishOps m (Scalar.base a) (by simp [finishOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [finishOps,Scalar.literals,Scalar.loweredOps,Named.Op.lower]) _ reg (Scalar.positive a) width
    intro i hi; rw [show Scalar.reads finishOps = {90,89,87} by decide] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact cube ▸ bw
    · exact height ▸ hw
    · exact root ▸ ws.root.trans (by omega)
  have eqL : (2^h n)*(2^h n)*((2^h n)^3*k n) = Lcap n := by
    rw [eqn,← sq,← pow_mul,Nat.mul_comm (h n),Nat.mul_comm]
    rfl
  have store : writesIn ({43,90}:Finset ℕ) finishOps m := by simp [finishOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame store,?_⟩
  change _ = (N n : ℤ) ∧ _ = (Lcap n : ℤ)
  rw [← eqL,← eqn]
  simp [finishOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cube,height,root,n]

theorem steps {w : Window} (a : Input) (m : Memory) {lev xs} (sz : sized w a lev xs)
    (dim : m 40 = a.n) (height : m 89 = (2^h a.n : ℕ))
    (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (three : m 15 = 3)
    (reg : 256 < w.hi) (dimRoom : a.n ≤ w.hi) :
    ∃ z j, Steps w Machine.intensity m z j ∧ j ≤ 15*a.n+14*3^a.n+40 ∧
      SameOutside writes m z ∧ z 42 = (3^a.n : ℕ) ∧ z 43 = (Lcap a.n : ℕ) ∧ z 90 = (N a.n : ℕ) := by
  let n := a.n
  have span : Scalar.base a ≤ (w.env 0).width := by simpa using Scalar.room a sz (n := 0) (by decide)
  have small (b j) (hb : b ≤ 9) (hj : j ≤ a.n) := (powerSmall a b j hb hj).trans span
  obtain ⟨u,r₁,f₁,v₁⟩ := Powers.dynamic (w := w) 42 15 40 3 n (by decide) (by decide) three dim zero one reg
    dimRoom (small 3 · (by decide) ·) (Rank.address_word w (by omega : 3 ≤ w.hi))
  have lit := Steps.atom (w := w) (m := u) (.const (83:Machine.Reg) 9) (by simp [Named.Op.lower]) (by
    have ww : bits (9:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 9 ≤ w.hi)
    simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,ww]; omega)
  let v := u.update 83 9
  have litRun : Steps w (block [.const 83 9]) u v 1 := lit.seq (Steps.skip w _)
  have f : SameOutside writes m v := (f₁.mono (by decide)).update (by decide) _
  obtain ⟨t,r₂,f₂,v₂⟩ := Powers.dynamic (w := w) 84 83 40 9 n (by decide) (by decide) (by simp [v])
    ((f 40 (by decide)).trans dim) ((f 12 (by decide)).trans zero) ((f 13 (by decide)).trans one) reg
    dimRoom (small 9 · (by decide) ·) (Rank.address_word w (by omega : 9 ≤ w.hi))
  have f' := f.trans (f₂.mono (show {84,212,ctl} ⊆ writes by decide))
  obtain ⟨s,r₃,f₃,v₃⟩ := Powers.dynamic (w := w) 85 14 40 2 n (by decide) (by decide)
    ((f' 14 (by decide)).trans two) ((f' 40 (by decide)).trans dim) ((f' 12 (by decide)).trans zero)
    ((f' 13 (by decide)).trans one) reg dimRoom (small 2 · (by decide) ·) (Rank.address_word w (by omega : 2 ≤ w.hi))
  have done := f'.trans (f₃.mono (show {85,212,ctl} ⊆ writes by decide))
  have c' : v 42 = (3^n : ℕ) := by simpa [v,Finsupp.update_apply] using v₁
  have c := (f₃ 42 (by decide)).trans ((f₂ 42 (by decide)).trans c')
  obtain ⟨init,fi,st⟩ := start a s ((f₃ 84 (by decide)).trans v₂) v₃ c ((done 13 (by decide)).trans one)
    ((done 12 (by decide)).trans zero) ((done 14 (by decide)).trans two) reg (Scalar.room a sz (by decide))
  obtain ⟨y,j,find,jc,fk,root⟩ := loop a 0 (3^n) _ st (k_pos _) (k_le_three_pow _) le_rfl reg (Scalar.room a sz (by decide))
  have narrow := fi.trans fk
  have all := done.trans (narrow.mono (show touched ⊆ writes by decide))
  have ws := Implementation.ClosureThreshold.widths a.n a.S
  have wH : ((2^h n)^3).size ≤ Scalar.base a := by
    have le : (2^h n)^3 ≤ N n := by
      change _ ≤ 2^(3*h n)*k n
      rw [← pow_mul,Nat.mul_comm (h n)]
      exact Nat.le_mul_of_pos_right _ (k_pos _)
    exact (Nat.size_le_size le).trans (ws.intensity.trans (by have := Scalar.threshold a; omega))
  obtain ⟨b,q,r₄,qc,f₄,v₄⟩ := Powers.literal (w := w) 90 89 3 (2^h n) (by decide) (by decide)
    ((all 89 (by decide)).trans height) ((all 12 (by decide)).trans zero) reg (fun e le =>
      (Nat.size_le_size (Nat.pow_le_pow_right (by positivity) le)).trans (wH.trans span))
  have ff := all.trans (f₄.mono (show {90,213} ⊆ writes by decide))
  obtain ⟨out,fo,number,cap⟩ := finish a b v₄ ((ff 89 (by decide)).trans height) ((f₄ 87 (by decide)).trans root)
    reg (Scalar.room a sz (by decide))
  have run := r₁.seq (litRun.seq (r₂.seq (r₃.seq (init.seq (find.seq (r₄.seq (out.seq (Steps.skip w _))))))))
  refine ⟨_,_,run,?_,ff.trans (fo.mono (by decide)),(fo 42 (by decide)).trans ((f₄ 42 (by decide)).trans
    ((narrow 42 (by decide)).trans c)),cap,number⟩
  simp only [Nat.sub_zero] at jc; change 5*n+5+(1+(5*n+5+(5*n+5+(4+(j+(q+(3+0))))))) ≤ _
  dsimp [n] at *; omega

end LinftySVP.Layered.Main.Impl.Merge.Intensity
