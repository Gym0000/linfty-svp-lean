import LinftySVP.Layered.Enumeration.Impl.Collect.Common

/-! Retain the integer-preimage solver's actual output array and its divisor
through the last remainder test. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open scoped Classical Matrix
open private Candidate.ReadWords Candidate.expWord Candidate.matrix_index
  from LinftySVP.Layered.Impl.Candidate
open Main.Impl Candidate.IntegerPreimage
open private Candidate.IntegerPreimage.divideTest
  Candidate.IntegerPreimage.KernelRegs Candidate.IntegerPreimage.KernelRegs.keep
  Candidate.IntegerPreimage.KernelRegs.mk
  Candidate.IntegerPreimage.KernelRegs.one Candidate.IntegerPreimage.KernelRegs.zero
  Candidate.IntegerPreimage.KernelRegs.dim Candidate.IntegerPreimage.KernelRegs.matrix
  Candidate.IntegerPreimage.KernelRegs.vector Candidate.IntegerPreimage.KernelRegs.gram
  Candidate.IntegerPreimage.KernelRegs.normal Candidate.IntegerPreimage.KernelRegs.adj
  Candidate.IntegerPreimage.KernelRegs.product Candidate.IntegerPreimage.KernelRegs.square
  Candidate.IntegerPreimage.MatrixAt Candidate.IntegerPreimage.VectorAt
  Candidate.IntegerPreimage.gram Candidate.IntegerPreimage.gramAddr
  Candidate.IntegerPreimage.normalAddr Candidate.IntegerPreimage.adjAddr
  Candidate.IntegerPreimage.productAddr Candidate.IntegerPreimage.areaEnd
  Candidate.IntegerPreimage.numerator Candidate.IntegerPreimage.scaleFactor
  Candidate.IntegerPreimage.scaled_gram Candidate.IntegerPreimage.adjWidth
  Candidate.IntegerPreimage.magnitude Candidate.IntegerPreimage.fullKernelCells
  Candidate.IntegerPreimage.scaled_magnitude Candidate.IntegerPreimage.multiply_magnitude
  Candidate.IntegerPreimage.matrix_vec_magnitude Candidate.IntegerPreimage.within_power
  Candidate.IntegerPreimage.ProductRoom Candidate.IntegerPreimage.rectanglePlan
  Candidate.IntegerPreimage.rectangular_room Candidate.IntegerPreimage.rectangle_product
  Candidate.IntegerPreimage.times_power Candidate.IntegerPreimage.product_after_bank
  Candidate.IntegerPreimage.load_factor Candidate.IntegerPreimage.productWithCells
  Candidate.IntegerPreimage.ProductPlan.frame Candidate.IntegerPreimage.productCells
  Candidate.IntegerPreimage.productScratch Candidate.IntegerPreimage.rect_vector
  Candidate.IntegerPreimage.start_remainders Candidate.IntegerPreimage.remainder_loop
  Candidate.IntegerPreimage.checkCells Candidate.IntegerPreimage.product_in_kernel
  from LinftySVP.Layered.Impl.Candidate
open Main.Impl.Candidate Candidate.IntegerPreimage

set_option maxRecDepth 6000

structure PreimageWords {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ)
    (hn : 0 < n) (b U : ℕ) (m : Memory) : Prop where
  regs : Candidate.IntegerPreimage.KernelRegs n b m
  factor : m 54 = Candidate.IntegerPreimage.scaleFactor C hn
  numeratorWords : Candidate.ReadWords m (Candidate.IntegerPreimage.productAddr b n) (List.ofFn (Candidate.IntegerPreimage.numerator C y))
  factorSize : (Candidate.IntegerPreimage.scaleFactor C hn).natAbs ≤ 2^U
  numeratorSize : ∀ z ∈ List.ofFn (Candidate.IntegerPreimage.numerator C y), z.natAbs ≤ 2^U
  tag : m 41 = if ∀ i, Candidate.IntegerPreimage.numerator C y i % Candidate.IntegerPreimage.scaleFactor C hn = 0 then 1 else 0

theorem divide_readback {w : Window} {m : Memory} {n b G U : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n) (det : C.det ≠ 0)
    (lo : 257 ≤ b) (room : Candidate.IntegerPreimage.areaEnd n b ≤ w.hi) (r : Candidate.IntegerPreimage.KernelRegs n b m)
    (gramData : Candidate.IntegerPreimage.MatrixAt m (Candidate.IntegerPreimage.gramAddr b n) (Candidate.IntegerPreimage.gram C))
    (adjData : Candidate.IntegerPreimage.MatrixAt m (Candidate.IntegerPreimage.adjAddr b n) (scaledAdj (Candidate.IntegerPreimage.gram C) (n-1)))
    (rhsData : Candidate.IntegerPreimage.VectorAt m (Candidate.IntegerPreimage.normalAddr b n) (Cᵀ.mulVec y))
    (gramSmall : Candidate.IntegerPreimage.magnitude (Candidate.IntegerPreimage.gram C) G) (rhsSmall : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G)
    (uB : (n+2)*Candidate.IntegerPreimage.adjWidth G n ≤ U) (word : 2*U+n+1 ≤ (w.env 0).width) :
    Path w (Candidate.IntegerPreimage.fullKernelCells b n) Candidate.IntegerPreimage.divideTest m (10*n*n+45*n+61)
      (PreimageWords C y hn b U) := by
  let A := Candidate.IntegerPreimage.gram C; let Q := scaledAdj A (n-1)
  let R := Cᵀ.mulVec y; let d := Candidate.IntegerPreimage.scaleFactor C hn
  let a := Candidate.IntegerPreimage.gramAddr b n; let q := Candidate.IntegerPreimage.adjAddr b n
  let p := Candidate.IntegerPreimage.productAddr b n; let rhs := Candidate.IntegerPreimage.normalAddr b n
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
  have pb : b ≤ p := by unfold p Candidate.IntegerPreimage.productAddr; omega
  have pl := lo.trans pb
  have ql := lo.trans (show b ≤ q by unfold q Candidate.IntegerPreimage.adjAddr; omega)
  have al := lo.trans (show b ≤ a by unfold a Candidate.IntegerPreimage.gramAddr; omega)
  have rl := lo.trans (show b ≤ rhs by unfold rhs Candidate.IntegerPreimage.normalAddr; omega)
  have endA : a+n*n ≤ rhs := by unfold a rhs Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.normalAddr; omega
  have endR : rhs+n ≤ q := by unfold rhs q Candidate.IntegerPreimage.normalAddr Candidate.IntegerPreimage.adjAddr; omega
  have endQ : q+n*n ≤ p := by unfold q p Candidate.IntegerPreimage.adjAddr Candidate.IntegerPreimage.productAddr; omega
  have endP : p+n*n = Candidate.IntegerPreimage.areaEnd n b := by unfold p Candidate.IntegerPreimage.productAddr Candidate.IntegerPreimage.areaEnd; ring
  have hiP : p+n*n ≤ w.hi := endP ▸ room
  have K := Candidate.IntegerPreimage.scaled_magnitude A gramSmall (n-1) (by omega)
  have small : G+(n-1)*Candidate.IntegerPreimage.adjWidth G n+n ≤ U := by
    have : G+n ≤ Candidate.IntegerPreimage.adjWidth G n := by unfold Candidate.IntegerPreimage.adjWidth; omega
    calc _ ≤ (n-1)*Candidate.IntegerPreimage.adjWidth G n+Candidate.IntegerPreimage.adjWidth G n := by omega
         _ = n*Candidate.IntegerPreimage.adjWidth G n := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
         _ ≤ _ := (Nat.mul_le_mul_right _ (by omega)).trans uB
  have boundQ : Candidate.IntegerPreimage.magnitude Q U := fun i j => Candidate.IntegerPreimage.within_power (K i j) (by omega)
  have room₁ : Candidate.IntegerPreimage.ProductRoom (Candidate.IntegerPreimage.rectanglePlan n n 1 1 a q p false) w :=
    Candidate.IntegerPreimage.rectangular_room false hn (by omega) (by omega) (by omega) (by omega) al ql pl
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl endQ)
  obtain ⟨u,k,prod,hk,fu,out⟩ := Candidate.IntegerPreimage.rectangle_product (w := w) false 45 47 48 7 4 4 (by decide)
    (Candidate.IntegerPreimage.KernelRegs.gram r) (Candidate.IntegerPreimage.KernelRegs.adj r) (Candidate.IntegerPreimage.KernelRegs.product r)
    (Candidate.IntegerPreimage.KernelRegs.dim r) (Candidate.IntegerPreimage.KernelRegs.one r) (Candidate.IntegerPreimage.KernelRegs.one r)
    (Candidate.IntegerPreimage.KernelRegs.one r) (Candidate.IntegerPreimage.KernelRegs.zero r) (Candidate.IntegerPreimage.KernelRegs.dim r)
    room₁ hn hn (by decide) A Q gramData adjData
    (fun i j => Candidate.IntegerPreimage.within_power (gramSmall i j) (by omega)) boundQ
    (Candidate.IntegerPreimage.times_power _ _) (by omega)
  have scalar : u p = d := by
    simpa [d,Candidate.IntegerPreimage.scaleFactor,Q,A] using out (⟨0,hn⟩:Fin n) (⟨0,hn⟩:Fin n) (by change 0<1; decide) (by change 0<1; decide)
  have dSmall : d.natAbs ≤ 2^U :=
    Candidate.IntegerPreimage.within_power (Candidate.IntegerPreimage.multiply_magnitude gramSmall K ⟨0,hn⟩ ⟨0,hn⟩) small
  have uR := Candidate.IntegerPreimage.KernelRegs.keep r fu (Candidate.IntegerPreimage.product_after_bank pl)
  obtain ⟨v,j,read,hl,fv,fac⟩ := Candidate.IntegerPreimage.load_factor (w := w)
    (Candidate.IntegerPreimage.KernelRegs.product uR) pl (by omega) scalar (Candidate.expWord dSmall (by omega))
  have keep (z : ℕ) (lz : 257 ≤ z) (sp : z < p) : v z = m z := by
    rw [fv z (by simp; omega),fu z (by
      simp [Candidate.IntegerPreimage.productWithCells,Candidate.IntegerPreimage.ProductPlan.frame,
        Candidate.IntegerPreimage.productCells,Candidate.IntegerPreimage.productScratch,Candidate.IntegerPreimage.rectanglePlan]; omega)]
  have vR := Candidate.IntegerPreimage.KernelRegs.keep uR fv (by decide)
  have room₂ : Candidate.IntegerPreimage.ProductRoom (Candidate.IntegerPreimage.rectanglePlan n 1 n 1 q rhs p false) w :=
    Candidate.IntegerPreimage.rectangular_room false hn le_rfl le_rfl (by omega) (by omega) ql rl pl
      (by omega) (by simp; omega) (by simp; omega) (Or.inl endQ) (Or.inl (by simp; omega))
  obtain ⟨t,l,mul,hm,ft,vec⟩ := Candidate.IntegerPreimage.rectangle_product false 47 46 48 4 7 4 (by decide)
    (Candidate.IntegerPreimage.KernelRegs.adj vR) (Candidate.IntegerPreimage.KernelRegs.normal vR) (Candidate.IntegerPreimage.KernelRegs.product vR)
    (Candidate.IntegerPreimage.KernelRegs.one vR) (Candidate.IntegerPreimage.KernelRegs.dim vR) (Candidate.IntegerPreimage.KernelRegs.one vR)
    (Candidate.IntegerPreimage.KernelRegs.one vR) (Candidate.IntegerPreimage.KernelRegs.zero vR) (Candidate.IntegerPreimage.KernelRegs.dim vR)
    room₂ le_rfl le_rfl (by decide) Q (fun i _ => R i)
    (fun i j => by have := Candidate.matrix_index i j; rw [keep _ (by omega) (by omega)]; exact adjData i j)
    (Candidate.IntegerPreimage.rect_vector fun i => by have := i.isLt; rw [keep _ (by omega) (by omega)]; exact rhsData i)
    boundQ (fun i _ => Candidate.IntegerPreimage.within_power (rhsSmall i) (by omega))
    (Candidate.IntegerPreimage.times_power _ _) (by omega)
  have keep54 : t 54 = d := (ft 54 (by
    simp [Candidate.IntegerPreimage.productWithCells,Candidate.IntegerPreimage.ProductPlan.frame,
      Candidate.IntegerPreimage.productCells,Candidate.IntegerPreimage.productScratch,Candidate.IntegerPreimage.rectanglePlan]; omega)).trans fac
  have reg := Candidate.IntegerPreimage.KernelRegs.keep vR ft (Candidate.IntegerPreimage.product_after_bank pl)
  let answers := List.ofFn (Candidate.IntegerPreimage.numerator C y)
  have length : answers.length = n := List.length_ofFn
  have lookup : Candidate.ReadWords t p answers := fun i hi => by
    have iW : i < n := length ▸ hi
    have line := vec ⟨i,iW⟩ (0:Fin 1) iW (by decide)
    change t (p+i*1+0) = Candidate.IntegerPreimage.numerator C y ⟨i,iW⟩ at line
    simpa only [answers,List.getElem_ofFn,Nat.mul_one,Nat.add_zero] using line
  obtain ⟨z,e,prepare,he,fz,initial⟩ := Candidate.IntegerPreimage.start_remainders (w := w)
    (Candidate.IntegerPreimage.KernelRegs.product reg) (length.symm ▸ (Candidate.IntegerPreimage.KernelRegs.dim reg))
    (Candidate.IntegerPreimage.KernelRegs.one reg) (Candidate.IntegerPreimage.KernelRegs.zero reg) keep54 (by omega) (by rw [length]; omega) (by omega)
  have live : Candidate.ReadWords z p answers := fun i hi => by rw [fz _ (by simp; omega)]; exact lookup i hi
  have adjBound (x : ℤ) (hx : x ∈ answers) : x.natAbs ≤ 2^U := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Candidate.IntegerPreimage.within_power (Candidate.IntegerPreimage.matrix_vec_magnitude K rhsSmall i) (by omega)
  obtain ⟨endState,f,loop,hf,ff,res⟩ := Candidate.IntegerPreimage.remainder_loop (w := w) answers initial live pl
    (by rw [length]; omega) (Candidate.IntegerPreimage.scaled_gram C det hn).1 adjBound dSmall (by omega)
  have f1 : Candidate.IntegerPreimage.productWithCells (Candidate.IntegerPreimage.rectanglePlan n n 1 1 a q p false) ⊆ Candidate.IntegerPreimage.fullKernelCells b n :=
    Candidate.IntegerPreimage.product_in_kernel pb (by change p+1*1 ≤ Candidate.IntegerPreimage.areaEnd n b; rw [← endP]; omega)
  have f2 : Candidate.IntegerPreimage.productWithCells (Candidate.IntegerPreimage.rectanglePlan n 1 n 1 q rhs p false) ⊆ Candidate.IntegerPreimage.fullKernelCells b n :=
    Candidate.IntegerPreimage.product_in_kernel pb (by change p+n*1 ≤ Candidate.IntegerPreimage.areaEnd n b; rw [← endP]; omega)
  have eq : (∀ x ∈ answers, x%d=0) ↔ (∀ i, Candidate.IntegerPreimage.numerator C y i % Candidate.IntegerPreimage.scaleFactor C hn = 0) := by
    simp [answers,List.mem_ofFn,d]
  rw [ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)] at res
  have stable (j : ℕ) (lo : j ≤ 50) (ne : j ≠ 41) : endState j = t j :=
    (ff j (by simp [Candidate.IntegerPreimage.checkCells]; omega)).trans (fz j (by simp; omega))
  exact ⟨endState,k+(j+(l+(e+f))),prod.seq (read.seq (mul.seq (prepare.seq loop))),
    by rw [length] at hf; ring_nf at hk hm ⊢; omega,
    (fu.mono f1).trans ((fv.mono (by intro i h; simp [Candidate.IntegerPreimage.fullKernelCells] at h ⊢; omega)).trans
      ((ft.mono f2).trans ((fz.mono (by intro i h; simp [Candidate.IntegerPreimage.fullKernelCells] at h ⊢; omega)).trans
        (ff.mono (by intro i h; simp [Candidate.IntegerPreimage.fullKernelCells,Candidate.IntegerPreimage.checkCells] at h ⊢; omega))))),
    Candidate.IntegerPreimage.KernelRegs.mk
      ((stable 4 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.one reg))
      ((stable 5 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.zero reg))
      ((stable 7 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.dim reg))
      ((stable 43 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.matrix reg))
      ((stable 44 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.vector reg))
      ((stable 45 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.gram reg))
      ((stable 46 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.normal reg))
      ((stable 47 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.adj reg))
      ((stable 48 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.product reg))
      ((stable 50 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.square reg)),
    (ff 54 (by decide)).trans ((fz 54 (by decide)).trans keep54),
    fun i hi => by rw [ff _ (by simp [Candidate.IntegerPreimage.checkCells]; omega)]; exact live i hi,
    dSmall, adjBound, res⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
