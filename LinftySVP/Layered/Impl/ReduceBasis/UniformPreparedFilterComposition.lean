import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterSort
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBody

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Filter (deltaAt keysAt auxAt afterKeys endAt)
set_option maxRecDepth 12000

def FilterKeysResource {m d} (B : Mat m d) (L : List (Coeff d)) (p s vp a ops pk : ℕ) (K : Budget) : Prop :=
  ∃ E : Finset ℕ, FragmentIn Filter.makeKeys E
    (fun v => Filter.Source B L p s vp a v ∧ v Filter.signed.val=(a:ℤ) ∧ v Sort.src.val=(keysAt a d (2*L.length):ℤ) ∧
      v Filter.bitsMax.val=1 ∧ Ledger v ops pk) (fun _ => True) K

def FilterScanResource {m d} (B : Mat m d) (S : List (Coeff d)) (p s a ops pk : ℕ) (K : Budget) : Prop :=
  ∀ kp, deltaAt a d S.length+d≤kp → kp+3*S.length≤afterKeys a d S.length →
    ∃ E : Finset ℕ, FragmentIn (MV.times 228 229 Sort.n Filter.testKey) E
      (fun v => BasisAt B p s v ∧ (∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<a) ∧ 257<a ∧ Literals v ∧
        Packed v a S ∧ Sort.Buffer v kp ((Filter.refs B a S).mergeSort Sort.order) ∧ v Sort.n.val=(S.length:ℤ) ∧
        v Sort.src.val=(kp:ℤ) ∧ v Filter.diff.val=(deltaAt a d S.length:ℤ) ∧ v Filter.accepted.val=(endAt a d S.length:ℤ) ∧
        v Filter.number.val=0 ∧ v wb.val=(C5.width B:ℤ) ∧ Ledger v ops pk) (fun _ => True) K

noncomputable def filterBudget {m d} (B : Mat m d) (L : List (Coeff d)) (a ops : ℕ) (keys sort scan : Budget) : Budget :=
  let n := 2*L.length
  let top := endAt a d n
  let init : Budget := ⟨13,257,(max 257 top).size⟩
  let last : Budget := ⟨2,257,max top.size (Filter.scanRun B L).out.length.size⟩
  init.join (keys.join ((sortPairBudget B (Filter.signedList L) ops sort).join (scan.join last)))

/-- All three inner budgets are fixed before the memory. The sort can flip
its source buffer, and the scan rule applies at the pointer actually returned. -/
theorem filterInOfPhases {m d} (B : Mat m d) (L : List (Coeff d)) (p s vp a ops pk : ℕ) (keys sort scan : Budget)
    (gen : FilterKeysResource B L p s vp a ops pk keys)
    (srt : SortResource (keysAt a d (Filter.signedList L).length) (auxAt a d (Filter.signedList L).length)
      (Filter.refs B a (Filter.signedList L)) sort)
    (test : let S := Filter.signedList L
      FilterScanResource B S p s a (ops+Filter.cost B S+Filter.sortingFee S.length (Filter.keyBits B S) d)
        (max pk (Filter.peakWidth B S)) scan) :
    let n := 2*L.length
    let ans := C5.filterFacets B L
    FragmentIn Filter.body (Filter.writeArea a d n) (fun v => Filter.Source B L p s vp a v ∧ v arena.val=(a:ℤ) ∧ Ledger v ops pk)
      (fun u => ∃ start : ℕ, a ≤ start ∧ start+ans.out.length*d≤endAt a d n ∧ u Enum.output.val=(start:ℤ) ∧
        u Enum.length.val=(ans.out.length:ℤ) ∧ Packed u start ans.out ∧ Ledger u (ops+ans.localOps) (max pk ans.peak))
      (filterBudget B L a ops keys sort scan) := by
  intro n ans
  apply runWithSpec (fun v h => by
    obtain ⟨u,start,ph,fr,post⟩ := Filter.body_correct B L v h.1 h.2.1 ops pk h.2.2
    exact ⟨_,ph,fr,start,post⟩)
  rintro w fit v ⟨h,ar,cash⟩
  let S := Filter.signedList L
  let dp := deltaAt a d n
  let x := keysAt a d n
  let floor := afterKeys a d n
  let top := endAt a d n
  have nS : S.length=n := Filter.signed_length L
  have hi : 257<a := by have := h.high; have := h.room; omega
  have ad : a≤dp := Nat.le_add_right ..
  have dx : dp+d=x := rfl
  have xf : x≤floor := by dsimp [floor,afterKeys,auxAt,x]; omega
  have inKeys (j : ℕ) (hit : j∈Filter.keyHeap a d n) : a≤j := by
    rcases Finset.mem_union.mp hit with f|g
    · exact (Finset.mem_Ico.mp f).1
    · have lo := (Finset.mem_Ico.mp g).1; change x≤j at lo; omega
  have inSort (j : ℕ) (hit : j∈Filter.indexSpace a d n) : a≤j := by
    have lo := (Finset.mem_Ico.mp hit).1; change x≤j at lo; omega
  have inScan (j : ℕ) (hit : j∈Filter.scanHeap a d n) : a≤j := by
    rcases Finset.mem_union.mp hit with f|g
    · exact ad.trans (Finset.mem_Ico.mp f).1
    · have lo := (Finset.mem_Ico.mp g).1; change floor≤j at lo; omega
  simp only [filterBudget,Budget.fits_join] at fit
  obtain ⟨ia,fk,fs,ftest,fin⟩ := fit
  obtain ⟨b,k,alloc,kf,vb,hdr,keyP,auxP,old,ct,bits⟩ := filterBuffersIn a d L.length w ia v ⟨ar,h.basis.columns,h.length,h.lit⟩
  have raw := h.run_keep (H := ∅) (vb.mono Finset.subset_union_left) (by decide) (by decide) (by simp)
  have bill := cash.keep vb (by decide) (by decide)
  obtain ⟨_,gen⟩ := gen
  obtain ⟨c,j,keysRun,jf,_⟩ := gen w fk b ⟨raw,hdr.base,keyP,bits,bill⟩
  obtain ⟨c',kr,bc,pre⟩ := Filter.keys_path raw hdr.base keyP bits ops pk bill
  obtain rfl : c=c' := kr.memory keysRun
  have cReg (r : R) (ok : r.val∉Filter.buildRegs) := bc r.val (Finset.notMem_union.mpr ⟨ok,fun h => by have := inKeys _ h; have := r.isLt; omega⟩)
  have ctx := raw.run_keep bc (by decide) (by decide) inKeys
  obtain ⟨e,l,sorted,lf,ce,kp,lo,up,ptr,records,signed,paid⟩ := sortPairIn B S ops pk hi sort srt w fs c
    ⟨nS ▸ (cReg Sort.n (by decide)).trans hdr.count,ctx.basis.columns,ctx.lit,nS ▸ (cReg Sort.src (by decide)).trans keyP,
      nS ▸ (cReg Sort.dst (by decide)).trans auxP,nS ▸ pre⟩
  rw [nS] at ce
  have eReg (r : R) (ok : r.val∉Filter.sortRegs) := ce r.val (Finset.notMem_union.mpr ⟨ok,fun h => by have := inSort _ h; have := r.isLt; omega⟩)
  have after := ctx.run_keep ce (by decide) (by decide) inSort
  have en : e Sort.n.val=(S.length:ℤ) := nS ▸ (eReg Sort.n (by decide)).trans ((cReg Sort.n (by decide)).trans hdr.count)
  have diff := (eReg Filter.diff (by decide)).trans ((cReg Filter.diff (by decide)).trans hdr.diff)
  have acc := (eReg Filter.accepted (by decide)).trans ((cReg Filter.accepted (by decide)).trans old)
  have num := (eReg Filter.number (by decide)).trans ((cReg Filter.number (by decide)).trans ct)
  obtain ⟨_,sc⟩ := test kp lo up
  obtain ⟨f,q,scanRun,qf,_⟩ := sc w ftest e ⟨after.basis,after.before,hi,after.lit,signed,records,en,ptr,nS ▸ diff,nS ▸ acc,num,after.width,paid⟩
  obtain ⟨f',bp,sr,ef,low,room,loc,len,out,billed⟩ := Filter.scan_path B S e after.basis after.before hi after.lit
    signed records en ptr lo up (nS ▸ diff) (nS ▸ acc) num after.width _ _ paid
  obtain rfl : f=f' := sr.memory scanRun
  rw [nS] at ef room
  have fz : f 44=0 := (ef 44 (Finset.notMem_union.mpr ⟨by decide,fun h => by have := inScan _ h; omega⟩)).trans after.lit.1
  have plen : f 210=((Filter.scanRun B L).out.length:ℤ) := len
  have cap : 257≤w.hi := fin.1
  have wide : max top.size (Filter.scanRun B L).out.length.size≤(w.env 0).width := fin.2
  have pw : addressBits bp≤(w.env 0).width := (Nat.size_le_size (by change bp≤endAt a d n; omega)).trans ((le_max_left ..).trans wide)
  let os : Ops := [mov Enum.output Filter.accepted,mov Enum.length Filter.number]
  have zW : Algorithm.bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w os f := by
    have stored : f 209=(bp:ℤ) := loc
    simp [os,mov,Enum.output,Enum.length,Filter.accepted,Filter.number,zero,safeBlock,safeOp,Named.Op.lower,bank,
      Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,stored,plen,fz,pw,
      show addressBits (Filter.scanRun B L).out.length≤_ from (le_max_right ..).trans wide,
      zW] <;> omega
  have suffix := appendSteps (xs := [Filter.sortCharge,Sort.code]) (ys := [MV.times 228 229 Sort.n Filter.testKey,block os])
    sorted (scanRun.seq ((Steps.block os safe).seq (Steps.skip _ _)))
  refine ⟨_,_,alloc.seq (keysRun.seq suffix),?_⟩
  change k≤13 at kf
  change k+(j+(l+(q+(2+0))))≤13+(keys.steps+((sortPairBudget B S ops sort).steps+(scan.steps+2)))
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
