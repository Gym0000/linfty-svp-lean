import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame
import LinftySVP.Layered.Impl.ReduceBasis.TopFillCharge

/-! Signed integer products and every partial row sum in the final SlideHead. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideHead
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

structure HeadRoom {d k} (w : Window) (U : Change d) (z : Coeff k) (p zp dst : ℕ) : Prop where
  dim : d < w.hi
  len : k < w.hi
  matrix : p+2*(d*d) < w.hi
  pointer : 257 < zp
  vector : zp+k < w.hi
  target : dst+d < w.hi
  cell : ∀ i j, bits (U i j) ≤ (w.env 0).width
  coeff : ∀ l, bits (z l) ≤ (w.env 0).width
  product : ∀ i j l, bits (U i j*z l) ≤ (w.env 0).width
  partialSum : ∀ i (j : ℕ), j ≤ d →
    bits (LLL.prefSum (fun t : Fin d => U i t*first z t) j) ≤ (w.env 0).width

theorem prefix_bits {d} (f : Fin d → ℤ) (W : ℕ) (term : ∀ j, bits (f j) ≤ W) :
    ∀ j ≤ d, bits (LLL.prefSum f j) ≤ W+j := by
  intro j hj
  induction j with
  | zero => rw [LLL.sum_zero]; exact Nat.zero_le _
  | succ n ih =>
    let i : Fin d := ⟨n,by omega⟩
    rw [show n+1=i.val+1 from rfl,LLL.sum_step f i]
    exact Random.bits_add_le _ _ (ih (by omega)) ((term i).trans (Nat.le_add_right ..))

private theorem productSafe {d k p zp dst} (w : Window) (U : Change d) (z : Coeff k)
    (bounds : HeadRoom w U z p zp dst) (i j : Fin d) (ok : j.val < k) (a : ℤ)
    (wa : bits a ≤ (w.env 0).width) (u : Memory) (hu : atTerm U z p zp dst i j a u) :
    safeBlock w productOps u := by
  let loc := p+2*(j.val*d+i.val)
  have ac : ((p : ℤ)+(((j.val : ℤ)*d+i.val)+((j.val : ℤ)*d+i.val))).toNat=loc := by
    dsimp [loc]; push_cast; omega
  have bv : ((zp : ℤ)+j.val).toNat=zp+j.val := by omega
  have high := hu.1.high
  have hp := bounds.pointer
  have top := bounds.matrix
  have endZ := bounds.vector
  have nb := bounds.dim
  have ix := Gram.index_lt j i
  have nx : loc≠143 := by omega
  have nz : zp+j.val≠143 := by omega
  have nz' : zp+j.val≠144 := by omega
  have a1 : u loc=U i j := hu.1.matrixWord i j
  have calcAddr (n : ℕ) (hn : n < w.hi) : bits (n : ℤ) ≤ (w.env 0).width := Top.bitsBelow hn
  have hmul := calcAddr (j.val*d) (by omega)
  have hindex := calcAddr (j.val*d+i.val) (by omega)
  have hoff := calcAddr ((j.val*d+i.val)+(j.val*d+i.val)) (by omega)
  have hloc := calcAddr (p+((j.val*d+i.val)+(j.val*d+i.val))) (by omega)
  have hzloc := calcAddr (zp+j.val) (by omega)
  push_cast at hmul hindex hoff hloc hzloc
  simp [productOps,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
    operands,Finsupp.update_apply,hu.1.rank,hu.1.matrix,hu.1.vector,hu.2.1,hu.2.2.1,hu.2.2.2,
    ac,bv,nx,nz,nz',a1,(by simpa [show zp≠0 by omega] using hu.1.answer ⟨j.val,ok⟩)]
  (repeat' apply And.intro) <;> first
    | assumption | exact bounds.cell i j | exact bounds.coeff ⟨j.val,ok⟩ | exact bounds.product i j ⟨j.val,ok⟩
    | exact Top.abBelow (by omega) | exact Top.bitsBelow (by omega) | omega

theorem headTermP {d k p zp dst} (w : Window) (U : Change d) (z : Coeff k)
    (bounds : HeadRoom w U z p zp dst) (i j : Fin d) (a : ℤ) (wa : bits a ≤ (w.env 0).width) :
    Top.PFrag w term arithmeticCells (atTerm U z p zp dst i j a)
      (fun v => v 142=a+U i j*first z j) 12 := by
  apply recoverPaid (SlideStraightCost.paid (termPath U z p zp dst i j a) (by rfl))
  intro u hu
  let os : Ops := [.sub 140 163 178]
  let v := evalBlock os u
  have high : ctl < w.hi := by change 256 < w.hi; have := bounds.pointer; have := bounds.vector; omega
  have hi : 256 < w.hi := high
  have dmax := bounds.dim
  have kmax := bounds.len
  have h0 : Steps w (Layered.block os) u v 1 := Steps.block _ (by
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hu.1.count,hu.2.2.1]
    window_close)
  have fr : SameOutside ({140} : Finset ℕ) u v := evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have pre : atTerm U z p zp dst i j a v :=
    ⟨hu.1.keep (fr.mono (by simp [area,rowCells,arithmeticCells])),
      (fr 180 (by decide)).trans hu.2.1,(fr 178 (by decide)).trans hu.2.2.1,(fr 142 (by decide)).trans hu.2.2.2⟩
  have tag : v 140=(k : ℤ)-j.val := by simp [v,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hu.1.count,hu.2.2.1]
  have wt : bits (v (140:R).val) ≤ (w.env 0).width := by
    change bits (v 140) ≤ _; rw [tag]; exact Top.fillNatDiffBits (Top.abBelow kmax) (Top.abBelow (j.isLt.trans dmax))
  by_cases hit : j.val < k
  · have nonnull := bounds.pointer
    have addr := bounds.vector
    have atZ : v (165:R).val=(zp : ℤ) := pre.1.vector
    have expr := Steps.block _ (productSafe w U z bounds i j hit a wa v pre)
    have test := Steps.ifTrue (r := (165:R)) (b := .skip) (by rw [atZ]; omega) high (by rw [atZ]; exact Top.bitsBelow (by omega : zp < w.hi)) expr
    exact ⟨_,_,h0.seq (Steps.ifTrue (by change 0<v 140; omega) high wt test)⟩
  · exact ⟨_,_,h0.seq (Steps.ifFalse (by change ¬0<v 140; omega) high wt (Steps.skip w v))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
