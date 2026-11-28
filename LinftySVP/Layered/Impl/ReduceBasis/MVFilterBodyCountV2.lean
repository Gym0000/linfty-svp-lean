import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBody
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterScanTotalV2
import LinftySVP.Layered.Impl.Grid.Link

/-! `Filter.body` at its actual count along the same run as `body_correct`.
Fifteen fixed instructions, the key creation and the accepting scan are paid
by the filter work without its sorting fee; the actual sort is returned with
the exact entry facts that `rank_sort_copy_paid` consumes. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

theorem Executed.count_congr {s t : Text} (h : Grid.Link.Equiv s t) {u v : Memory} (run : Physical s u v) :
    Executed.count s u=Executed.count t u := by
  obtain ⟨b,go⟩ := run
  obtain ⟨k,st,_⟩ := go b.window b.fits_window
  rw [Executed.of_steps st,Executed.of_steps (Grid.Link.steps h st)]

theorem pair_equiv (a b : Text) : Grid.Link.Equiv (seqs [a,b]) (.seq a b) := by
  intro pc
  simp only [seqs,List.foldr_cons,List.foldr_nil,Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,
    List.append_nil]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 12000

theorem body_count {m d p s vp a : ℕ} (B : Mat m d) (L : List (Coeff d)) (v : Memory) (h : Source B L p s vp a v)
    (arenaP : v arena.val=(a : ℤ)) (ops pk : ℕ) (cash : Ledger v ops pk) (hd : 0<d) (ne : L≠[]) :
    let n := 2*L.length
    ∃ c : Memory, Sort.Layout (keysAt a d n) (auxAt a d n) (refs B a (signedList L)).length ∧
      c Sort.src.val=(keysAt a d n : ℤ) ∧ c Sort.dst.val=(auxAt a d n : ℤ) ∧
      c Sort.n.val=((refs B a (signedList L)).length : ℤ) ∧ Literals c ∧
      Sort.Buffer c (keysAt a d n) (refs B a (signedList L)) ∧ c rank.val=(d : ℤ) ∧
      c bitsMax.val=(maxBits (keyedList B L) : ℤ) ∧
      Ledger c (ops+cost B (signedList L)) (max pk (peakWidth B (signedList L))) ∧
      Executed.count body v+sortingFee (keyedList B L).length (maxBits (keyedList B L)) d ≤
        (C5.filterFacets B L).work+20+Executed.count (.seq sortCharge Sort.code) c := by
  intro n
  let S := signedList L
  let x := keysAt a d n
  let floor := afterKeys a d n
  let top := endAt a d n
  have nS : S.length=n := signed_length L
  have hi : 257<a := by have := h.high; have := h.room; omega
  have xf : x≤floor := by dsimp [floor,afterKeys,auxAt,x]; omega
  let dp := deltaAt a d n
  have ad : a≤dp := Nat.le_add_right ..
  have dx : dp+d=x := rfl
  have ft : floor≤top := Nat.le_add_right ..
  have inKeys (j : ℕ) (hit : j∈keyHeap a d n) : a≤j ∧ j<top := by
    rcases Finset.mem_union.mp hit with f|f <;> obtain ⟨lo,up⟩ := Finset.mem_Ico.mp f
    · change j<dp at up; omega
    · change x≤j at lo; change j<x+3*n at up; have endKey : x+3*n≤floor := Nat.le_add_right ..; omega
  have inSort (j : ℕ) (hit : j∈indexSpace a d n) : a≤j ∧ j<top := by
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; change x≤j at lo; change j<floor at up; omega
  obtain ⟨b,alloc,vb,hdr,keyP,auxP,old,ct,bits⟩ := buffers_path v arenaP h.basis.columns h.length h.lit
  have raw := h.run_keep (H := ∅) (vb.mono Finset.subset_union_left) (by decide) (by decide) (by simp)
  obtain ⟨c,keys,bc,pre⟩ := keys_path raw hdr.base keyP bits ops pk (cash.keep vb (by decide) (by decide))
  have made := keys_and_reserve raw hd ne hdr.base keyP bits ops pk (cash.keep vb (by decide) (by decide))
  have cReg (r : R) (ok : r.val∉buildRegs) := bc r.val (Finset.notMem_union.mpr ⟨ok,fun x => by have := (inKeys _ x).1; have := r.isLt; omega⟩)
  have ctx := raw.run_keep bc (by decide) (by decide) (fun j hit => (inKeys j hit).1)
  have nC : c Sort.n.val=(S.length : ℤ) := by rw [nS]; exact (cReg Sort.n (by decide)).trans hdr.count
  have srcC : c Sort.src.val=(keysAt a d S.length : ℤ) := by rw [nS]; exact (cReg Sort.src (by decide)).trans keyP
  have dstC : c Sort.dst.val=(auxAt a d S.length : ℤ) := by rw [nS]; exact (cReg Sort.dst (by decide)).trans auxP
  obtain ⟨e,kp,sorted,ce,lo,up,ptr,records,signed,paid⟩ := sorted_path B S ops pk c hi nC
    ctx.basis.columns ctx.lit srcC dstC (by (rw [nS]; exact pre))
  rw [nS] at ce
  have eReg (r : R) (ok : r.val∉sortRegs) := ce r.val (Finset.notMem_union.mpr ⟨ok,fun x => by have := (inSort _ x).1; have := r.isLt; omega⟩)
  have after := ctx.run_keep ce (by decide) (by decide) (fun j hit => (inSort j hit).1)
  have nE : e Sort.n.val=(S.length : ℤ) := by rw [nS]; exact (eReg Sort.n (by decide)).trans ((cReg Sort.n (by decide)).trans hdr.count)
  have dE : e diff.val=(deltaAt a d S.length : ℤ) := by rw [nS]; exact (eReg diff (by decide)).trans ((cReg diff (by decide)).trans hdr.diff)
  have aE : e accepted.val=(endAt a d S.length : ℤ) := by rw [nS]; exact (eReg accepted (by decide)).trans ((cReg accepted (by decide)).trans old)
  have zE : e number.val=0 := (eReg number (by decide)).trans ((cReg number (by decide)).trans ct)
  obtain ⟨f,bp,run,_⟩ := scan_path B S e after.basis after.before hi after.lit signed records nE ptr lo up dE aE zE after.width _ _ paid
  have scanned := scan_debit B S e after.basis after.before hi after.lit signed records nE ptr lo up dE aE zE after.width _ _ paid
  let feeOps := [mov Enum.output accepted,mov Enum.length number]
  have store := Physical.blockRun feeOps f (by simp [feeOps,mov,Named.Op.lower])
  have tail := Physical.append (xs := [sortCharge,Sort.code]) (ys := [times 228 229 Sort.n testKey,block feeOps]) sorted
    (run.seq (store.seq (Physical.skip _)))
  have whole := alloc.seq (keys.seq tail)
  have bufC : Executed.count buffers v ≤ 13 := Executed.straight_bound alloc (by rfl)
  have feeC : Executed.count (block feeOps) f ≤ 2 := Executed.straight_bound store (by rfl)
  have sortEq := Executed.count_congr (pair_equiv sortCharge Sort.code) sorted
  have work : (C5.filterFacets B L).work=cost B (signedList L)+
      sortingFee (keyedList B L).length (maxBits (keyedList B L)) d+(scanRun B L).localOps := by
    rw [filter_model B L]; simp [Run.work,cost]
  have xa : x+3*n=auxAt a d n := rfl
  have inLen : (refs B a S).length=n := by rw [refs_length,nS]
  refine ⟨c,⟨by dsimp [keysAt,deltaAt]; omega,by dsimp [auxAt,keysAt,deltaAt]; omega,Or.inl (by rw [inLen]; exact le_rfl)⟩,
    by simpa [nS] using srcC,by simpa [nS] using dstC,by rw [refs_length]; exact nC,ctx.lit,pre.records,ctx.basis.columns,
    pre.bits,pre.paid,?_⟩
  change Executed.count (.seq buffers (.seq makeKeys (seqs ([sortCharge,Sort.code]++[times 228 229 Sort.n testKey,block feeOps])))) v+_ ≤ _
  rw [Executed.seq alloc (keys.seq tail),Executed.seq keys tail,
    Executed.append_count (xs := [sortCharge,Sort.code]) (ys := [times 228 229 Sort.n testKey,block feeOps]) sorted
      (run.seq (store.seq (Physical.skip _)))]
  change _+(_+(_+Executed.count (.seq (times 228 229 Sort.n testKey) (.seq (block feeOps) .skip)) e))+_ ≤ _
  rw [Executed.seq run (store.seq (Physical.skip _)),Executed.seq store (Physical.skip _),Executed.skip,sortEq]
  change _ ≤ 5+(S.map testReserve).sum+(scanRun B L).localOps at scanned
  change Executed.count makeKeys b+(S.map testReserve).sum ≤ cost B S at made
  change _ = cost B S+_+_ at work
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
