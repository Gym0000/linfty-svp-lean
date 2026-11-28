import LinftySVP.Layered.Impl.ReduceBasis.MVFilterSort
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterScan

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

private theorem area_bounds (a d n : ℕ) : keyHeap a d n ⊆ Finset.Ico a (endAt a d n) ∧ indexSpace a d n ⊆ Finset.Ico a (endAt a d n) ∧ scanHeap a d n ⊆ Finset.Ico a (endAt a d n) := by
  refine ⟨?_,?_,?_⟩ <;> intro j hit <;>
    simp [keyHeap,indexSpace,scanHeap,words,endAt,afterKeys,auxAt,keysAt,deltaAt] at hit ⊢ <;> omega

theorem body_correct : BodyCorrect := by
  intro m d p s vp a B L v h arena ops pk cash result
  let S := signedList L
  let n := 2*L.length
  let floor := afterKeys a d n
  let top := endAt a d n
  let D := writeArea a d n
  have nS : S.length=n := signed_length L
  have hi : 257<a := by have := h.high; have := h.room; omega
  have floorHigh : a ≤ floor := by dsimp [floor,afterKeys,auxAt,keysAt,deltaAt]; omega
  have push {K : Finset ℕ} (low : K⊆mutable) : K⊆D := low.trans Finset.subset_union_left
  have bounds := area_bounds a d n
  have above {H : Finset ℕ} (sub : H ⊆ Finset.Ico a top) (j : ℕ) (hit : j∈H) := (Finset.mem_Ico.mp (sub hit)).1
  obtain ⟨b,alloc,vb,hdr,keyP,auxP,old,ct,bits⟩ := buffers_path v arena h.basis.columns h.length h.lit
  have raw := h.run_keep (H := ∅) (vb.mono Finset.subset_union_left) (by decide) (by decide) (by simp)
  obtain ⟨c,keys,bc,pre⟩ := keys_path raw hdr.base keyP bits ops pk (cash.keep vb (by decide) (by decide))
  have cReg := registersOutside bc (fun j hit => by have := above bounds.1 j hit; omega)
  have ctx := raw.run_keep bc (by decide) (by decide) (above bounds.1)
  obtain ⟨e,kp,sorted,ce,lo,up,ptr,records,signed,paid⟩ := sorted_path B S ops pk c hi (by rw [nS]; exact (cReg Sort.n (by decide)).trans hdr.count)
    ctx.basis.columns ctx.lit (by rw [nS]; exact (cReg Sort.src (by decide)).trans keyP)
    (by rw [nS]; exact (cReg Sort.dst (by decide)).trans auxP) (by (rw [nS]; exact pre))
  rw [nS] at ce
  have eReg := registersOutside ce (fun j hit => by have := above bounds.2.1 j hit; omega)
  have after := ctx.run_keep ce (by decide) (by decide) (above bounds.2.1)
  obtain ⟨f,bp,run,ef,low,room,loc,len,out,billed⟩ := scan_path B S e after.basis after.before hi after.lit signed records
    (by rw [nS]; exact (eReg Sort.n (by decide)).trans ((cReg Sort.n (by decide)).trans hdr.count)) ptr lo up
    (by rw [nS]; exact (eReg diff (by decide)).trans ((cReg diff (by decide)).trans hdr.diff))
    (by rw [nS]; exact (eReg accepted (by decide)).trans ((cReg accepted (by decide)).trans old))
    ((eReg number (by decide)).trans ((cReg number (by decide)).trans ct)) after.width _ _ paid
  rw [nS] at ef low room
  let feeOps := [mov Enum.output accepted,mov Enum.length number]
  let u := evalBlock feeOps f
  let T : Finset ℕ := {198,199}
  obtain ⟨store, fu⟩ := Physical.blockFrame feeOps f T
  have fz : f 44=0 := (ef 44 (Finset.notMem_union.mpr ⟨by decide,fun z => by have := above bounds.2.2 _ z; omega⟩)).trans after.lit.1
  let ans := scanRun B L
  have plen : f 210=(ans.out.length : ℤ) := len
  have pointer : f 209=(bp : ℤ) := loc
  have ret : u Enum.output.val=(bp : ℤ) ∧ u Enum.length.val=(ans.out.length : ℤ) := by
    simp [u,feeOps,mov,number,accepted,Enum.output,Enum.length,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,plen,pointer,fz]
  have subK : buildWrites a d n⊆D := Finset.union_subset_union (by decide : buildRegs⊆mutable) bounds.1
  have subS : sortRegs∪indexSpace a d n⊆D := Finset.union_subset_union (by decide : sortRegs⊆mutable) bounds.2.1
  have subT : scanWrites a d n⊆D := Finset.union_subset_union (by decide : scanRegs⊆mutable) bounds.2.2
  have vu := ((((vb.mono (push (by decide))).trans (bc.mono subK)).trans (ce.mono subS)).trans (ef.mono subT)).trans (fu.mono (push (by decide)))
  have tail := Physical.append (xs := [sortCharge,Sort.code]) (ys := [times 228 229 Sort.n testKey,block feeOps]) sorted (run.seq (store.seq (Physical.skip _)))
  rw [show result=C5.filterFacets B L from rfl,filter_model]
  refine ⟨_,bp,alloc.seq (keys.seq tail),vu,by change floor≤bp at low; omega,room.le,ret.1,ret.2,out.keep fu ?_,?_⟩
  · intro j hit; have lo := (Finset.mem_Ico.mp hit).1; change floor≤bp at low; simp [T]; omega
  · have final := billed.keep fu (by decide) (by decide)
    simpa [S,keyBits,keyedList,scanRun,cost,peakWidth,Nat.add_assoc,max_assoc] using final

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
