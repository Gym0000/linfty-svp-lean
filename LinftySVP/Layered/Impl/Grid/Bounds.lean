import LinftySVP.Layered.Impl.Grid.Clear
import LinftySVP.Layered.Impl.Grid.Sampler

/-! A common width for the physical Gram factors, signed numerator matrix,
least period and whole rejection rank. The rank bound uses the computed
common divisor before raising to n, so it applies also to period one. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Bounds
open Algorithm Structured Model
open scoped Matrix
open Prime.Prepare (denominator integers)
open private GramRun.adj_width GramRun.width_base from LinftySVP.Layered.Impl.Grid.GramRun
open private Candidate.IntegerPreimage.multiply_magnitude Candidate.IntegerPreimage.adjWidth
  from LinftySVP.Layered.Impl.Candidate

def clearBits (n T : ℕ) := T+(n*n)*T
def factorBits (n T : ℕ) := 2*GramRun.width n (clearBits n T)+n
def divisorBits (n T : ℕ) := 2*factorBits n T+T
def coeffBits (n T : ℕ) := 2*factorBits n T+T+(n*n)*T
def rankBits (n T : ℕ) := divisorBits n T*n
def budget (n T : ℕ) := 100*(n+2)^8*(T+1)

theorem sizes (n T : ℕ) :
    clearBits n T+1 ≤ budget n T ∧ factorBits n T+1 ≤ budget n T ∧
    divisorBits n T+1 ≤ budget n T ∧ coeffBits n T+1 ≤ budget n T ∧
    rankBits n T+1 ≤ budget n T := by
  simp only [clearBits,factorBits,divisorBits,coeffBits,rankBits,budget,GramRun.width,
    Candidate.IntegerPreimage.adjWidth]
  constructor <;> repeat' apply And.intro
  all_goals ring_nf; omega

theorem budget_fits (a : Input) : budget a.n (payloadBits a) ≤ (a.n+a.S+payloadBits a+2)^2 := by
  let X := a.n+a.S+payloadBits a+2
  have dim : 100*(a.n+2)^8 ≤ payloadBits a := by
    have p := (Nat.pow_le_pow_left (show a.n+2 ≤ a.n+a.S+2 by omega) 8).trans
      (Nat.pow_le_pow_right (show 0 < a.n+a.S+2 by omega) (by decide : 8 ≤ 256))
    have h := Nat.mul_le_mul (by decide : 100 ≤ 10^20) p
    unfold payloadBits; omega
  rw [budget,pow_two]
  exact Nat.mul_le_mul (dim.trans (by omega)) (by omega)

private theorem times_pow {a b K L : ℕ} (ha : a ≤ 2^K) (hb : b ≤ 2^L) :
    a*b ≤ 2^(K+L) := (Nat.mul_le_mul ha hb).trans_eq (pow_add ..).symm

private theorem bit_of_abs {x t : ℕ} (h : x ≤ 2^t) : x.size ≤ t+1 :=
  (Nat.size_le_size h).trans_eq Nat.size_pow

structure Inputs {n} (d : GridData n) (T : ℕ) : Prop where
  num : ∀ i j, (d.gamma.basis i j).num.natAbs ≤ 2^T
  den : ∀ i j, (d.gamma.basis i j).den ≤ 2^T
  meshNum : d.delta.num.natAbs ≤ 2^T
  meshDen : d.delta.den ≤ 2^T

theorem clear_width {n} {d : GridData n} {T : ℕ} (h : Inputs d T) :
    denominator d.gamma.basis ≤ 2^((n*n)*T) ∧
      Products.matrixWidth (integers d.gamma.basis) (clearBits n T) := by
  have prod : denominator d.gamma.basis ≤ 2^((n*n)*T) := by
    unfold Prime.Prepare.denominator
    calc
      _ ≤ ∏ _i : Fin n, ∏ _j : Fin n, 2^T :=
        Finset.prod_le_prod (fun i _ => Finset.prod_le_prod fun j _ => h.den i j)
      _ = _ := by simp [← pow_mul]; ring_nf
  refine ⟨prod,fun i j => ?_⟩
  unfold Prime.Prepare.integers
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact times_pow (h.num i j) ((Nat.div_le_self ..).trans prod)

private theorem factors {n} {d : GridData n} {T : ℕ} (hn : 0 < n) (h : Inputs d T) :
    let C := integers d.gamma.basis
    (Gram.signed C hn).natAbs ≤ 2^factorBits n T ∧ Products.matrixWidth (Gram.inverseNum C) (factorBits n T) := by
  let C := integers d.gamma.basis
  let U := GramRun.width n (clearBits n T)
  obtain ⟨_,cw⟩ := clear_width h
  obtain ⟨g,q⟩ := GramRun.adj_width C cw
  have G := GramRun.width_base n (clearBits n T)
  have cU : Products.matrixWidth C U := fun i j =>
    (cw i j).trans (Nat.pow_le_pow_right (by decide) (show clearBits n T ≤ U by dsimp [U]; omega))
  have gU : Products.matrixWidth (Gram.normal C) U := fun i j =>
    (g i j).trans (Nat.pow_le_pow_right (by decide) G)
  have s := Candidate.IntegerPreimage.multiply_magnitude gU q ⟨0,hn⟩ ⟨0,hn⟩
  refine ⟨?_,fun i j => ?_⟩
  · unfold factorBits; rw [two_mul]; exact s
  · unfold factorBits; rw [two_mul]; exact (Candidate.IntegerPreimage.multiply_magnitude cU q) j i

theorem form_bounds {n} {d : GridData n} {T : ℕ} (hn : 0 < n) (nz : d.gamma.basis.det ≠ 0)
    (h : Inputs d T) :
    let f := Gram.form d hn nz
    f.divisor ≤ 2^divisorBits n T ∧ Products.matrixWidth f.coeff (coeffBits n T) ∧
      ((period d)^n).size ≤ rankBits n T+1 := by
  let f := Gram.form d hn nz
  let C := integers d.gamma.basis
  let s := Gram.signed C hn
  obtain ⟨sc,_⟩ := clear_width h
  obtain ⟨sign,adj⟩ := factors hn h
  have D : f.divisor ≤ 2^divisorBits n T := by
    change s.natAbs^2*d.delta.den ≤ _
    unfold divisorBits; rw [two_mul,pow_two]
    exact times_pow (times_pow sign sign) h.meshDen
  have H : Products.matrixWidth f.coeff (coeffBits n T) := by
    intro i j
    change (s*d.delta.num*(denominator d.gamma.basis:ℤ)*Gram.inverseNum C i j).natAbs ≤ _
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have b := times_pow (times_pow (times_pow sign h.meshNum) sc) (adj i j)
    exact b.trans_eq (congrArg (fun e : ℕ => 2^e) (by unfold coeffBits; ring))
  have radix : period d ≤ 2^divisorBits n T := by rw [period_eq f]; exact (Nat.div_le_self ..).trans D
  refine ⟨D,H,bit_of_abs ?_⟩
  exact (Nat.pow_le_pow_left radix n).trans_eq (pow_mul ..).symm

theorem data_fits {n} {d : GridData n} {T : ℕ} (hn : 0 < n) (nz : d.gamma.basis.det ≠ 0)
    (h : Inputs d T) :
    let f := Gram.form d hn nz
    f.divisor.size ≤ budget n T ∧ (∀ z ∈ flat f.coeff, bits z ≤ budget n T) ∧
      ((period d)^n).size ≤ budget n T := by
  obtain ⟨ds,mat,rk⟩ := form_bounds hn nz h
  obtain ⟨_,_,bD,bC,bR⟩ := sizes n T
  refine ⟨(bit_of_abs ds).trans bD,?_,rk.trans bR⟩
  intro z hz
  obtain ⟨row,hr,mem⟩ := List.mem_flatten.mp hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact (bit_of_abs (mat i j)).trans bC

end LinftySVP.Layered.Main.Impl.Grid.Bounds
