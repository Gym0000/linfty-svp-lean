import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterStart
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterSort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

/-- Store contract of Sort.code, independent of the filtering ledger. -/
def SortResource (p q : ℕ) (xs : List Sort.Key) (b : Budget) : Prop :=
  ∃ D : Finset ℕ, FragmentIn Sort.code D (fun v => v Sort.src.val=(p:ℤ) ∧ v Sort.dst.val=(q:ℤ) ∧
    v Sort.n.val=(xs.length:ℤ) ∧ Literals v ∧ Sort.Buffer v p xs) (fun _ => True) b

noncomputable def sortPairBudget {m d} (B : Mat m d) (S : List (Coeff d)) (ops : ℕ) (sort : Budget) :=
  (⟨21+5*S.length.size,257,sortChargeWords S.length d (Filter.keyBits B S) (ops+Filter.cost B S)⟩ : Budget).join sort

theorem sortPairIn {m d a : ℕ} (B : Mat m d) (S : List (Coeff d)) (ops pk : ℕ) (hi : 257<a) (sort : Budget)
    (resource : SortResource (Filter.keysAt a d S.length) (Filter.auxAt a d S.length) (Filter.refs B a S) sort) :
    let n := S.length
    let fee := Filter.sortingFee n (Filter.keyBits B S) d
    FragmentIn (seqs [Filter.sortCharge,Sort.code]) (Filter.sortRegs ∪ Filter.indexSpace a d n)
      (fun v => v Sort.n.val=(n:ℤ) ∧ v rank.val=(d:ℤ) ∧ Literals v ∧ v Sort.src.val=(Filter.keysAt a d n:ℤ) ∧
        v Sort.dst.val=(Filter.auxAt a d n:ℤ) ∧ Filter.Prefix B a (Filter.keysAt a d n) ops pk S v)
      (fun u => ∃ kp, Filter.deltaAt a d n+d≤kp ∧ kp+3*n≤Filter.afterKeys a d n ∧ u Sort.src.val=(kp:ℤ) ∧
        Sort.Buffer u kp ((Filter.refs B a S).mergeSort Sort.order) ∧ Packed u a S ∧
        Ledger u (ops+Filter.cost B S+fee) (max pk (Filter.peakWidth B S)))
      (sortPairBudget B S ops sort) := by
  intro n fee
  apply runWithSpec (fun v h => by
    obtain ⟨u,kp,ref,fr,post⟩ := Filter.sorted_path B S ops pk v hi h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    exact ⟨_,ref,fr,kp,post⟩)
  rintro w fit v ⟨num,dim,lit,key,aux,pre⟩
  obtain ⟨fc,fs⟩ := Budget.fits_join.mp fit
  obtain ⟨c,k,charge,kf,vc,_⟩ := filterSortChargeIn n d (Filter.keyBits B S) (ops+Filter.cost B S) (max pk (Filter.peakWidth B S))
    w fc v ⟨num,dim,pre.bits,lit,pre.paid⟩
  have low : a ≤ Filter.keysAt a d n := by dsimp [Filter.keysAt,Filter.deltaAt]; omega
  have buf := pre.records.keep vc (by
    intro j hit; have lo := (Finset.mem_Ico.mp hit).1
    exact fun q => by have small := (Finset.mem_Ico.mp ((by decide : Filter.sortFeeRegs ⊆ Face.bankArea) q)).2; omega)
  have length : (Filter.refs B a S).length=n := by simp [Filter.refs,n]
  obtain ⟨_,run⟩ := resource
  obtain ⟨out,l,srt,lf,_⟩ := run w fs c ⟨(vc _ (by decide)).trans key,(vc _ (by decide)).trans aux,
    length ▸ (vc _ (by decide)).trans num,local_literals (vc.mono (by decide : Filter.sortFeeRegs⊆locals 217)) lit,buf⟩
  refine ⟨_,_,charge.seq (srt.seq (Steps.skip _ _)),?_⟩
  change k+(l+0) ≤ (21+5*n.size)+sort.steps
  change k≤21+5*n.size at kf
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
