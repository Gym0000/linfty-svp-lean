import LinftySVP.Layered.Impl.ReduceBasis.MVEnumSettle
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorCopyCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVPickDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open private C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi

/-- Uniform bounds for the exact two-register parity wrapper. The only high
reads are the d words of the signed input, one per digit. -/
theorem key_run {d} (z : Coeff d) (src dst : R) (p : ℕ) (high : 257<p) (w : Window)
    (room : p+d≤w.hi) (wide : addressBits p+addressBits d+d+zwidth z+1 ≤ (w.env 0).width)
    (a : Memory) (base : a src.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a)
    (vec : ∀ j : Fin d, a (p+j.val)=z j) :
    ∃ v, Steps w (keyOf src dst) a v (9*d+10) ∧ SameOutside (keyWrites dst) a v ∧ v dst.val=(C5.parity z : ℤ) := by
  let os : Ops := [mov 80 src,mov 81 rank]
  let b := evalBlock os a
  have zeroA : a 44=0 := lit.1
  change a 161=(d : ℤ) at dim
  have srcBound := src.isLt
  have destBound := dst.isLt
  have tight : 256<w.hi := by omega
  have w0 : bits (0 : ℤ)≤(w.env 0).width := by simp [FasterSVP.RAM.bits]
  have safe : safeBlock w os a := by
    simp [os,mov,rank,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,base,dim,zeroA] <;> omega
  have enter := Steps.block os safe
  have fr := evalBlock_frame (ops := os) (m := a) (d := ({80,81} : Finset ℕ)) (by simp [os,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have bp : b 80=(p : ℤ) := by simp [b,os,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,zeroA]
  have bd : b 81=(d : ℤ) := by simp [b,os,mov,zero,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,zeroA]
  obtain ⟨u,go,uf,key⟩ := Parity.run z bp bd high room (by omega) (fun i => (SlideMemory.digit_le_width z i).trans (by omega))
    (fun j => (fr _ (by simp; omega)).trans (vec j))
  have uz := (uf 44 (by decide)).trans ((fr 44 (by decide)).trans zeroA)
  have wk : bits (C5.parity z : ℤ)≤d := Nat.size_le.mpr (C5.parity_bound z)
  change addressBits (C5.parity z)≤d at wk
  have lastSafe : safeOp w u ((mov dst 82).lower bank 0) := by
    simp [mov,zero,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,key,uz]; omega
  let v := ((mov dst 82).lower bank 0).eval u false
  have last : Steps w (op (mov dst 82)) u v 1 := Steps.atom _ (by simp [mov,Named.Op.lower]) lastSafe
  have all := enter.seq (go.seq (last.seq (Steps.skip w v)))
  obtain ⟨e,actual,frame,res⟩ := key_path z src dst p a high base dim lit vec
  have path : Steps w (keyOf src dst) a v (9*d+10) := by
    change Steps w _ a v (2+((9*d+7)+(1+0))) at all
    rwa [show 2+((9*d+7)+(1+0))=9*d+10 by omega] at all
  exact ⟨v,path,actual.memory path ▸ frame,actual.memory path ▸ res⟩

theorem key_count {d} (z : Coeff d) (src dst : R) (p : ℕ) (a : Memory) (hp : 257<p)
    (base : a src.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a)
    (vec : ∀ j : Fin d, a (p+j.val)=z j) : Executed.count (keyOf src dst) a=9*d+10 := by
  let b : Budget := ⟨9*d+10,p+d,addressBits p+addressBits d+d+zwidth z+1⟩
  obtain ⟨_,run,_,_⟩ := key_run z src dst p hp b.window b.fits_window.1 b.fits_window.2 a base dim lit vec
  exact Executed.of_steps run

namespace Enum

theorem settle_count {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    {j : ℕ} {q : ℚ} {z : Coeff d} (selected : Pop.Selected a (some (j,q,z))) (located : Pop.Located tb d n a) :
    Executed.count (seqs settleParts) a ≤ 10+11*d := by
  obtain ⟨i,eq,ptr,rep⟩ := locate located selected
  let k := Slots.atIndex tb d i.val
  have high := h.layout.above
  have gap := h.layout.residual
  have ordered := h.ordered
  have low : tb≤k := Nat.le_add_right ..
  have kh : 257<k := by omega
  have fee := copyZ_count current Pop.winner zp (k+1) a high (Or.inr (by omega)) (by decide) (by decide)
    h.currentPtr ptr h.input.matrix.columns h.input.literals
  obtain ⟨b,copy,_,_⟩ := copyZ_path current Pop.winner zp (k+1) z a high (by decide) (by decide)
    h.currentPtr ptr h.input.matrix.columns h.input.literals rep (ReadableDuring.right (by omega))
  have set := Physical.blockRun settleOps b (by simp [settleOps,qmov,mov,Named.Op.lower])
  change Executed.count (.seq (copyZ current Pop.winner) (.seq (block settleOps) .skip)) a≤_
  rw [Executed.seq copy (set.seq (Physical.skip _)),Executed.seq set (Physical.skip _),Executed.skip,
    Executed.block settleOps b (by simp [settleOps,qmov,mov,Named.Op.lower])]
  change _+(5+0)≤_; omega

end Enum
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
