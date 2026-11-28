import LinftySVP.Layered.Impl.Build.RightCore
import LinftySVP.Layered.Impl.Grid.Products

noncomputable section
set_option maxRecDepth 4000
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open private Grid.Products.product_writes from LinftySVP.Layered.Impl.Grid.Products
open Algorithm Structured Model Kit Candidate Candidate.IntegerPreimage
open scoped Matrix BigOperators Classical
open private Candidate.Path Candidate.expWord Candidate.matrix_index
  from LinftySVP.Layered.Impl.Candidate
open private IntegerPreimage.KernelRegs.gram IntegerPreimage.KernelRegs.adj IntegerPreimage.KernelRegs.product IntegerPreimage.KernelRegs.normal IntegerPreimage.KernelRegs.dim IntegerPreimage.KernelRegs.one IntegerPreimage.KernelRegs.zero
  IntegerPreimage.matrix_vec_magnitude
  IntegerPreimage.multiply_magnitude
  IntegerPreimage.product_after_bank
  IntegerPreimage.mul_vec_injective
  IntegerPreimage.ProductPlan.frame
  IntegerPreimage.rectangle_product
  IntegerPreimage.product_in_kernel
  IntegerPreimage.productWithCells
  IntegerPreimage.rectangular_room
  IntegerPreimage.scaled_magnitude
  IntegerPreimage.KernelRegs.keep
  IntegerPreimage.fullKernelCells
  IntegerPreimage.productScratch
  IntegerPreimage.build_adj_spec
  IntegerPreimage.rectanglePlan
  IntegerPreimage.makeNormalRhs
  IntegerPreimage.matrixAt_keep
  IntegerPreimage.vectorAt_keep
  IntegerPreimage.productCells
  IntegerPreimage.within_power
  IntegerPreimage.gram_and_rhs
  IntegerPreimage.scaleFactor
  IntegerPreimage.scaled_gram
  IntegerPreimage.productAddr
  IntegerPreimage.productWith
  IntegerPreimage.ProductRoom
  IntegerPreimage.rect_vector
  IntegerPreimage.times_power
  IntegerPreimage.load_factor
  IntegerPreimage.adjust_gram
  IntegerPreimage.adjustCells
  IntegerPreimage.KernelRegs
  IntegerPreimage.normalAddr
  IntegerPreimage.adjust_low
  IntegerPreimage.numerator
  IntegerPreimage.magnitude
  IntegerPreimage.adjustFee
  IntegerPreimage.MatrixAt
  IntegerPreimage.VectorAt
  IntegerPreimage.adjWidth
  IntegerPreimage.gramAddr
  IntegerPreimage.makeGram
  IntegerPreimage.buildAdj
  IntegerPreimage.solveFee
  IntegerPreimage.buildFee
  IntegerPreimage.areaEnd
  IntegerPreimage.adjAddr
  IntegerPreimage.gram
  from LinftySVP.Layered.Impl.Candidate

open private IntegerPreimage.normal_matrix IntegerPreimage.normal_vector
  from LinftySVP.Layered.Impl.Candidate

/-- All four products and the adjugate preserve the input matrix, its RHS,
and the address registers subsequently used by the coordinate loop. -/
def solveWrites (b n : ℕ) := Finset.Ico 54 110 ∪ {256} ∪
  Finset.Ico (IntegerPreimage.gramAddr b n) (workspaceEnd n b)

private theorem writes_product {n c r s p q o b : ℕ} (transp : Bool)
    (low : IntegerPreimage.gramAddr b n ≤ o) (high : o+r*s ≤ workspaceEnd n b) :
    IntegerPreimage.productWithCells (IntegerPreimage.rectanglePlan n c r s p q o transp) ⊆ solveWrites b n := by
  apply (Grid.Products.product_writes transp).trans
  intro j hj
  simp only [Grid.Products.writes,solveWrites,show ctl=256 from rfl,Finset.mem_union,Finset.mem_singleton,
    Finset.mem_Ico] at hj ⊢; omega

private theorem normal_tight {n b T E : ℕ} {w : Window} {m : Memory}
    (C : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (hn : 0 < n) (lo : 257 ≤ b) (room : IntegerPreimage.areaEnd n b ≤ w.hi) (r : IntegerPreimage.KernelRegs n b m)
    (mat : IntegerPreimage.MatrixAt m b C) (vec : IntegerPreimage.VectorAt m (b+n*n) v)
    (mw : IntegerPreimage.magnitude C T) (vw : ∀ i, (v i).natAbs ≤ 2^T)
    (grow : n*2^(2*T) ≤ 2^E) (word : max (2*T) E+1 ≤ (w.env 0).width) :
    Candidate.Path w (solveWrites b n) (.seq IntegerPreimage.makeGram IntegerPreimage.makeNormalRhs) m
      (n*(n*(10*n+14)+10)+15+(n*(10*n+24)+15))
      (fun u => IntegerPreimage.KernelRegs n b u ∧ IntegerPreimage.MatrixAt u (IntegerPreimage.gramAddr b n) (IntegerPreimage.gram C) ∧
        IntegerPreimage.VectorAt u (IntegerPreimage.normalAddr b n) (Cᵀ.mulVec v)) := by
  obtain ⟨u,k,gramRun,hk,fu,gramData⟩ := IntegerPreimage.normal_matrix C hn lo room r mat mw grow word
  have ru := IntegerPreimage.KernelRegs.keep r fu (IntegerPreimage.product_after_bank (by simp [IntegerPreimage.rectanglePlan,IntegerPreimage.gramAddr]; omega))
  have keep (a : ℕ) (alo : 257 ≤ a) (ahi : a < IntegerPreimage.gramAddr b n) : a ∉
      IntegerPreimage.productWithCells (IntegerPreimage.rectanglePlan n n n n b b (IntegerPreimage.gramAddr b n) true) := by
    simp [IntegerPreimage.productWithCells,IntegerPreimage.ProductPlan.frame,IntegerPreimage.rectanglePlan,IntegerPreimage.productCells,IntegerPreimage.productScratch]
    omega
  obtain ⟨z,j,rhsRun,hj,fz,rhs⟩ := IntegerPreimage.normal_vector C v hn lo room ru
    (IntegerPreimage.matrixAt_keep mat fu (by intro a alo ahi; exact keep a (by omega) (by unfold IntegerPreimage.gramAddr; omega)))
    (IntegerPreimage.vectorAt_keep vec fu (by intro a alo ahi; exact keep a (by omega) (by unfold IntegerPreimage.gramAddr; omega)))
    mw vw grow word
  have matRead := IntegerPreimage.matrixAt_keep gramData fz (by
    intro a alo ahi
    simp [IntegerPreimage.productWithCells,IntegerPreimage.ProductPlan.frame,IntegerPreimage.productCells,IntegerPreimage.productScratch,IntegerPreimage.rectanglePlan]
    unfold IntegerPreimage.gramAddr IntegerPreimage.normalAddr at *
    omega)
  have fr₁ := writes_product (p := b) (q := b) (n := n) (c := n) (r := n) (s := n) (b := b) (o := IntegerPreimage.gramAddr b n) true
    le_rfl (by simp [workspaceEnd,IntegerPreimage.gramAddr,IntegerPreimage.areaEnd]; omega)
  have fr₂ := writes_product (p := b) (q := b+n*n) (n := n) (c := 1) (r := n) (s := 1) (b := b) (o := IntegerPreimage.normalAddr b n) true
    (by simp [IntegerPreimage.gramAddr,IntegerPreimage.normalAddr]; omega) (by simp [workspaceEnd,IntegerPreimage.normalAddr,IntegerPreimage.areaEnd]; omega)
  exact ⟨z,k+j,gramRun.seq rhsRun,by omega,(fu.mono fr₁).trans (fz.mono fr₂),
    IntegerPreimage.KernelRegs.keep ru fz (IntegerPreimage.product_after_bank (by simp [IntegerPreimage.rectanglePlan,IntegerPreimage.normalAddr]; omega)),matRead,rhs⟩

private theorem products_tight {w : Window} {m : Memory} {n b G U : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n)
    (lo : 257 ≤ b) (room : IntegerPreimage.areaEnd n b ≤ w.hi) (r : IntegerPreimage.KernelRegs n b m)
    (gramData : IntegerPreimage.MatrixAt m (IntegerPreimage.gramAddr b n) (IntegerPreimage.gram C))
    (adjData : IntegerPreimage.MatrixAt m (IntegerPreimage.adjAddr b n) (scaledAdj (IntegerPreimage.gram C) (n-1)))
    (rhsData : IntegerPreimage.VectorAt m (IntegerPreimage.normalAddr b n) (Cᵀ.mulVec y))
    (gramSmall : IntegerPreimage.magnitude (IntegerPreimage.gram C) G) (rhsSmall : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G)
    (uB : (n+2)*IntegerPreimage.adjWidth G n ≤ U) (word : 2*U+n+1 ≤ (w.env 0).width) :
    Candidate.Path w (solveWrites b n) quotientProducts m (10*n*n+45*n+61)
      (fun l => l 54 = denominator C hn ∧ IntegerPreimage.VectorAt l (IntegerPreimage.productAddr b n) (numerators C y)) := by
  let A := IntegerPreimage.gram C
  let Q := scaledAdj A (n-1)
  let R := Cᵀ.mulVec y
  let d := IntegerPreimage.scaleFactor C hn
  let a := IntegerPreimage.gramAddr b n
  let q := IntegerPreimage.adjAddr b n
  let p := IntegerPreimage.productAddr b n
  let rhs := IntegerPreimage.normalAddr b n
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
  have pb : b ≤ p := by unfold p IntegerPreimage.productAddr; omega
  have pl := lo.trans pb
  have ql := lo.trans (show b ≤ q by unfold q IntegerPreimage.adjAddr; omega)
  have al := lo.trans (show b ≤ a by unfold a IntegerPreimage.gramAddr; omega)
  have rl := lo.trans (show b ≤ rhs by unfold rhs IntegerPreimage.normalAddr; omega)
  have endA : a+n*n ≤ rhs := by unfold a rhs IntegerPreimage.gramAddr IntegerPreimage.normalAddr; omega
  have endR : rhs+n ≤ q := by unfold rhs q IntegerPreimage.normalAddr IntegerPreimage.adjAddr; omega
  have endQ : q+n*n ≤ p := by unfold q p IntegerPreimage.adjAddr IntegerPreimage.productAddr; omega
  have endP : p+n*n = IntegerPreimage.areaEnd n b := by unfold p IntegerPreimage.productAddr IntegerPreimage.areaEnd; ring
  have hiP : p+n*n ≤ w.hi := endP ▸ room
  have K := IntegerPreimage.scaled_magnitude A gramSmall (n-1) (by omega)
  have small : G+(n-1)*IntegerPreimage.adjWidth G n+n ≤ U := by
    have p : G+n ≤ IntegerPreimage.adjWidth G n := by unfold IntegerPreimage.adjWidth; omega
    calc _ ≤ (n-1)*IntegerPreimage.adjWidth G n+IntegerPreimage.adjWidth G n := by omega
         _ = n*IntegerPreimage.adjWidth G n := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
         _ ≤ _ := (Nat.mul_le_mul_right _ (by omega)).trans uB
  have boundA : IntegerPreimage.magnitude A U := fun i j => IntegerPreimage.within_power (gramSmall i j) (by omega)
  have boundQ : IntegerPreimage.magnitude Q U := fun i j => IntegerPreimage.within_power (K i j) (by omega)
  have boundR (i : Fin n) : (R i).natAbs ≤ 2^U := IntegerPreimage.within_power (rhsSmall i) (by omega)
  have room₁ : IntegerPreimage.ProductRoom (IntegerPreimage.rectanglePlan n n 1 1 a q p false) w :=
    IntegerPreimage.rectangular_room false hn (by omega) (by omega) (by omega) (by omega) al ql pl
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl endQ)
  obtain ⟨u,k,prod,hk,fu,out⟩ := IntegerPreimage.rectangle_product (w := w) false 45 47 48 7 4 4 (by decide) (IntegerPreimage.KernelRegs.gram r) (IntegerPreimage.KernelRegs.adj r) (IntegerPreimage.KernelRegs.product r)
    (IntegerPreimage.KernelRegs.dim r) (IntegerPreimage.KernelRegs.one r) (IntegerPreimage.KernelRegs.one r) (IntegerPreimage.KernelRegs.one r) (IntegerPreimage.KernelRegs.zero r) (IntegerPreimage.KernelRegs.dim r) room₁ (show 1 ≤ n from hn) (show 1 ≤ n from hn) (by decide) A Q gramData adjData
    boundA boundQ (IntegerPreimage.times_power _ _) (by omega)
  have scalar : u p = d := by
    simpa [d,IntegerPreimage.scaleFactor,Q,A] using out (⟨0,hn⟩:Fin n) (⟨0,hn⟩:Fin n) (by change 0<1; decide) (by change 0<1; decide)
  have dSmall : d.natAbs ≤ 2^U :=
    IntegerPreimage.within_power (IntegerPreimage.multiply_magnitude gramSmall K ⟨0,hn⟩ ⟨0,hn⟩) small
  have uR := IntegerPreimage.KernelRegs.keep r fu (IntegerPreimage.product_after_bank pl)
  obtain ⟨v,j,read,hl,fv,fac⟩ := IntegerPreimage.load_factor (w := w) (IntegerPreimage.KernelRegs.product uR) pl (by omega) scalar (Candidate.expWord dSmall (by omega))
  have keep (z : ℕ) (lz : 257 ≤ z) (sp : z < p) : v z = m z := by
    rw [fv z (by simp; omega),fu z (by
      simp [IntegerPreimage.productWithCells,IntegerPreimage.ProductPlan.frame,IntegerPreimage.productCells,IntegerPreimage.productScratch,IntegerPreimage.rectanglePlan]
      omega)]
  have qRead : IntegerPreimage.MatrixAt v q Q := by
    intro i j
    have idx := Candidate.matrix_index i j
    rw [keep _ (by omega) (by omega)]
    exact adjData i j
  have rRead : IntegerPreimage.VectorAt v rhs R := by
    intro i
    have idx := i.isLt
    rw [keep _ (by omega) (by omega)]
    exact rhsData i
  have vR := IntegerPreimage.KernelRegs.keep uR fv (by decide)
  have room₂ : IntegerPreimage.ProductRoom (IntegerPreimage.rectanglePlan n 1 n 1 q rhs p false) w :=
    IntegerPreimage.rectangular_room false hn le_rfl le_rfl (by omega) (by omega) ql rl pl
      (by omega) (by simp; omega) (by simp; omega) (Or.inl endQ) (Or.inl (by simp; omega))
  obtain ⟨t,l,mul,hm,ft,vec⟩ := IntegerPreimage.rectangle_product false 47 46 48 4 7 4 (by decide)
    (IntegerPreimage.KernelRegs.adj vR) (IntegerPreimage.KernelRegs.normal vR) (IntegerPreimage.KernelRegs.product vR) (IntegerPreimage.KernelRegs.one vR) (IntegerPreimage.KernelRegs.dim vR) (IntegerPreimage.KernelRegs.one vR) (IntegerPreimage.KernelRegs.one vR) (IntegerPreimage.KernelRegs.zero vR) (IntegerPreimage.KernelRegs.dim vR) room₂
    le_rfl le_rfl (by decide) Q (fun i _ => R i) qRead (IntegerPreimage.rect_vector rRead) boundQ (fun i _ => boundR i)
    (IntegerPreimage.times_power _ _) (by omega)
  have keep54 : t 54 = d := (ft 54 (by
    simp [IntegerPreimage.productWithCells,IntegerPreimage.ProductPlan.frame,IntegerPreimage.productCells,IntegerPreimage.productScratch,IntegerPreimage.rectanglePlan]; omega)).trans fac
  have f1 := writes_product (b := b) (n := n) (c := n) (r := 1) (s := 1) (p := a) (q := q) (o := p) false
    (by change a ≤ p; omega) (by change p+1*1 ≤ IntegerPreimage.areaEnd n b; rw [← endP]; omega)
  have f2 := writes_product (b := b) (n := n) (c := 1) (r := n) (s := 1) (p := q) (q := rhs) (o := p) false
    (by change a ≤ p; omega) (by change p+n*1 ≤ IntegerPreimage.areaEnd n b; rw [← endP]; omega)
  have factor : ({54}:Finset ℕ) ⊆ solveWrites b n := by simp [solveWrites]
  refine ⟨t,k+(j+l),prod.seq (read.seq mul),?_,(fu.mono f1).trans ((fv.mono factor).trans (ft.mono f2)),
    keep54,?_⟩
  · ring_nf at hk hm ⊢; omega
  · intro i
    have line := vec i (0:Fin 1) i.isLt (by decide)
    change t (p+i.val*1+0) = IntegerPreimage.numerator C y i at line
    simpa only [p,numerators,Nat.mul_one,Nat.add_zero] using line

theorem tight_path {w : Window} {m : Memory} {n p T : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n)
    (lo : 257 ≤ p) (cap : IntegerPreimage.areaEnd n p ≤ w.hi) (regs : IntegerPreimage.KernelRegs n p m)
    (read : IntegerPreimage.MatrixAt m p C) (vec : IntegerPreimage.VectorAt m (p+n*n) y)
    (cW : IntegerPreimage.magnitude C T) (yW : ∀ i, (y i).natAbs ≤ 2^T)
    (cost : width n T ≤ (w.env 0).width) :
    ∃ q e, Steps w code m q e ∧ e ≤ charge n ∧ SameOutside (solveWrites p n) m q ∧
      q 54 = denominator C hn ∧ IntegerPreimage.VectorAt q (outputPtr p n) (numerators C y) := by
  let G := 2*T+n
  let U := (n+2)*IntegerPreimage.adjWidth G n
  have cost' : 2*U+n+1 ≤ (w.env 0).width := cost
  have gW : G ≤ U := by
    have g : G ≤ IntegerPreimage.adjWidth G n := by unfold IntegerPreimage.adjWidth; omega
    exact g.trans (Nat.le_mul_of_pos_left (IntegerPreimage.adjWidth G n) (show 0 < n+2 by omega))
  obtain ⟨z,j,normal,hj,fz,r2,gramData,rhs⟩ := normal_tight C y hn lo cap regs read vec cW yW
    (IntegerPreimage.times_power n (2*T)) (by (rw [max_eq_right (Nat.le_add_right _ _)]; omega))
  have transposeW : IntegerPreimage.magnitude Cᵀ T := fun i j => cW j i
  have gramW : IntegerPreimage.magnitude (IntegerPreimage.gram C) G := by
    unfold G
    rw [two_mul]
    exact IntegerPreimage.multiply_magnitude transposeW cW
  have rhsW : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G := by
    unfold G
    rw [two_mul]
    exact IntegerPreimage.matrix_vec_magnitude transposeW yW
  obtain ⟨t,l,adj,hl,ft,Q⟩ := IntegerPreimage.build_adj_spec (IntegerPreimage.gram C) gramW hn lo cap cost' r2 gramData
  have r3 := IntegerPreimage.KernelRegs.keep r2 ft (IntegerPreimage.adjust_low lo)
  have gramRead := IntegerPreimage.matrixAt_keep gramData ft (IntegerPreimage.adjust_gram lo)
  have rhs' := IntegerPreimage.vectorAt_keep rhs ft (by intro j lo hi; simp [IntegerPreimage.adjustCells,IntegerPreimage.normalAddr,IntegerPreimage.adjAddr,IntegerPreimage.areaEnd] at *; omega)
  obtain ⟨q,e,run,he,fq,out⟩ := products_tight C y hn lo cap r3 gramRead Q rhs'
    gramW rhsW (show (n+2)*IntegerPreimage.adjWidth G n ≤ U from le_rfl) cost'
  have sub : IntegerPreimage.adjustCells p n ⊆ solveWrites p n := by
    intro i hi; simp [IntegerPreimage.adjustCells,solveWrites,workspaceEnd,IntegerPreimage.gramAddr,IntegerPreimage.adjAddr] at *; omega
  exact ⟨q,j+(l+e),normal.seq (adj.seq run),by unfold charge IntegerPreimage.solveFee; omega,
    fz.trans ((ft.mono sub).trans fq),out⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
