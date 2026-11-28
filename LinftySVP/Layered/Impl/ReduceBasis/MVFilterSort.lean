import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeys
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterOrder

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def indexSpace (a d n : ℕ) := Finset.Ico (keysAt a d n) (afterKeys a d n)
def sortRegs := sortFeeRegs∪Sort.passRegs

theorem sorted_path {m d a : ℕ} (B : Mat m d) (S : List (Coeff d)) (ops pk : ℕ) (v : Memory) (hi : 257<a)
    (nReg : v Sort.n.val=(S.length : ℤ)) (dim : v rank.val=(d : ℤ)) (lit : Literals v)
    (keyP : v Sort.src.val=(keysAt a d S.length : ℤ)) (auxP : v Sort.dst.val=(auxAt a d S.length : ℤ))
    (pre : Prefix B a (keysAt a d S.length) ops pk S v) :
    let n := S.length
    let fee := sortingFee n (keyBits B S) d
    ∃ (u : Memory) (kp : ℕ), Physical (seqs [sortCharge,Sort.code]) v u ∧ SameOutside (sortRegs∪indexSpace a d n) v u ∧
      deltaAt a d n+d≤kp ∧ kp+3*n≤afterKeys a d n ∧ u Sort.src.val=(kp : ℤ) ∧
      Sort.Buffer u kp ((refs B a S).mergeSort Sort.order) ∧ Packed u a S ∧ Ledger u (ops+cost B S+fee) (max pk (peakWidth B S)) := by
  intro n fee
  let x := keysAt a d n
  let y := auxAt a d n
  have ka : a+n*d≤x := Nat.le_add_right ..
  have xa : x+3*n=y := rfl
  have ea : y+3*n=afterKeys a d n := rfl
  have xh : 257<x := by omega
  have yh : 257<y := by omega
  have inLen : (refs B a S).length=n := refs_length ..
  obtain ⟨b,pay,vb,cash⟩ := sort_fee_path n d (keyBits B S) _ _ v nReg dim pre.bits lit pre.paid
  have data := pre.records.keep vb (by
    intro i hit; have lo := (Finset.mem_Ico.mp hit).1; change x ≤ i at lo
    exact fun x => by have u := (Finset.mem_Ico.mp ((show sortFeeRegs⊆Face.bankArea by decide) x)).2; omega)
  have lay : Sort.Layout x y (refs B a S).length := ⟨xh,yh,Or.inl (by rw [inLen,xa])⟩
  obtain ⟨u,sort,bu,pointers⟩ := Sort.code_path (refs B a S) lay b ((vb _ (by decide)).trans keyP) ((vb _ (by decide)).trans auxP)
    (by rw [inLen]; exact (vb _ (by decide)).trans nReg) (local_literals (vb.mono (by decide : sortFeeRegs⊆locals 256)) lit) data
  let D := sortRegs∪indexSpace a d n
  have sub : Sort.sortWrites x y (refs B a S).length⊆D := Finset.union_subset_union (by decide : Sort.passRegs⊆sortRegs) (by
    intro i hit; rw [inLen] at hit; rcases Finset.mem_union.mp hit with h|h <;> obtain ⟨lo,up⟩ := Finset.mem_Ico.mp h <;>
      apply Finset.mem_Ico.mpr <;> change x≤ i ∧ i<y+3*n <;> omega)
  have fr : SameOutside D v u := (vb.mono ((show sortFeeRegs⊆sortRegs by decide).trans Finset.subset_union_left)).trans (bu.mono sub)
  have get (r : R) (free : r.val∉Sort.passRegs) := bu r.val (Finset.notMem_union.mpr ⟨free,fun hit => by
    have := r.isLt; rcases Finset.mem_union.mp hit with h|h <;> have := (Finset.mem_Ico.mp h).1 <;> omega⟩)
  obtain ⟨kp,_,side,pointer,_,record⟩ := pointers.data
  have loc : kp=x ∨ kp=y := side.imp And.left And.left
  refine ⟨_,kp,pay.seq (sort.seq (Physical.skip _)),fr,?_,?_,pointer,record,pre.words.keep fr ?_,
    (get ledger (by decide)).trans cash.1,(get peak (by decide)).trans cash.2⟩
  · change x≤kp; omega
  · change kp+3*n≤y+3*n; omega
  · intro i hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit
    exact Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp ((show sortRegs⊆Face.bankArea by decide) x)).2; omega,
       fun hit => by have l := (Finset.mem_Ico.mp hit).1; change x ≤ i at l; change i<a+n*d at up; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
