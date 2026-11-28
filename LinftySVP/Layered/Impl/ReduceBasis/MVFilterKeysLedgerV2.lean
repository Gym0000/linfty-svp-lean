import LinftySVP.Layered.Impl.ReduceBasis.MVFilterSignedDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeys
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit ArrayKernel C5
open private key_allowance from LinftySVP.Layered.Impl.ReduceBasis.MVFilterSignedDebitV2
set_option maxRecDepth 12000

def testReserve {d} (z : Coeff d) := 64+15*d+SlideMemory.vectorFee d (zwidth z)

theorem reserve_total {m d} (B : Mat m d) (hd : 0<d) (xs : List (Coeff d)) :
    2*(xs.map testReserve).sum ≤ cost B xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    let K := C5.width B+zwidth z
    have cap := key_allowance m d K (by dsimp [K,C5.width]; omega) (by dsimp [K,C5.width]; omega)
      (by dsimp [K,C5.width,zwidth]; omega)
    have vec : SlideMemory.vectorFee d (zwidth z) ≤ SlideMemory.vectorFee d K := by
      dsimp only [SlideMemory.vectorFee,SlideMeasure.cost,K]; gcongr; omega
    have unit : 2*testReserve z ≤ arithmeticFee K := by unfold testReserve; omega
    change 2*(testReserve z+(zs.map testReserve).sum) ≤ arithmeticFee K+cost B zs
    omega

theorem keys_half {m d B L p s vp a v} (base : @Source m d B L p s vp a v) (hd : 0<d) (ne : L≠[])
    (dp : v signed.val=(a : ℤ)) (kpR : v Sort.src.val=(keysAt a d (2*L.length) : ℤ))
    (bits : v bitsMax.val=1) (ops pk : ℕ) (bill : Ledger v ops pk) :
    2*Executed.count makeKeys v ≤ cost B (signedList L) := by
  let n := 2*L.length
  let kp := keysAt a d n
  let D := buildWrites a d n
  let W := keyRegs∪keyHeap a d n
  have high := base.high
  have ah : 257<a := by have := base.room; omega
  have kh : a+n*d≤kp := Nat.le_add_right ..
  have above (i : ℕ) (h : i∈keyHeap a d n) : a ≤ i := by
    rcases Finset.mem_union.mp h with f|g
    · exact (Finset.mem_Ico.mp f).1
    · have lo := (Finset.mem_Ico.mp g).1; change kp≤ i at lo; omega
  let S (i : ℕ) := signedList (L.take i)
  let fee (z : Coeff d) := arithmeticFee (C5.width B+zwidth z)
  let F (j : ℕ) := cost B (S j)/2
  have changeCost (j : Fin L.length) : cost B (S (j.val+1))=cost B (S j.val)+fee L[j]+fee (-L[j]) := by
    have shape : S (j.val+1)=(S j.val++[L[j]])++[-L[j]] := by
      simp only [S,List.take_succ_eq_append_getElem j.isLt,signedList,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
      rfl
    rw [shape,cost_append,cost_append]
  have allow (j : Fin L.length) : F j.val+(5+6)≤F (j.val+1) := by
    have lo : 64≤fee L[j] := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 8)
    dsimp only [F]; rw [changeCost]; omega
  let I (i : ℕ) (u : Memory) := SameOutside D v u ∧ Prefix B a kp ops pk (S i) u
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable (i : ℕ) {b c : Memory} (fr : SameOutside (cursors 228 229) b c) (h : I i b) : I i c :=
    ⟨h.1.trans (fr.mono ctr),h.2.keepBank fr ah (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have step (i : Fin L.length) (b : Memory) (h : I i.val b) (ix : b 228=(i.val : ℤ))
      (_ : b 229=((L.length-i.val : ℕ) : ℤ)) (_ : b 45=1) : ∃ u, Physical (.seq (makeKey false) (makeKey true)) b u ∧ SameOutside W b u ∧ I (i.val+1) u ∧ F i.val+(5+6)+Executed.count (.seq (makeKey false) (makeKey true)) b≤F (i.val+1) := by
    let old := S i.val
    let z := L[i]
    have length : old.length=2*i.val := by simp [old,S,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    have each (minus : Bool) (xs : List (Coeff d)) (atN : xs.length<n) (u : Memory) (start : SameOutside D v u)
        (pre : Prefix B a kp ops pk xs u) (current : u 228=(i.val : ℤ)) :
        ∃ e, Physical (makeKey minus) u e ∧ SameOutside W u e ∧ Prefix B a kp ops pk (xs++[oriented minus z]) e ∧ 2*(12+Executed.count (makeKey minus) u)≤fee (oriented minus z) := by
      have source := base.run_keep start (by decide) (by decide) above
      have reg (j : R) (free : j.val∉buildRegs) := start j.val (Finset.notMem_union.mpr ⟨free,fun h => by have := above _ h; have := j.isLt; omega⟩)
      have ll := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
      have jj := Nat.mul_le_mul_right d (Nat.succ_le_of_lt atN)
      rw [Nat.succ_mul] at ll jj
      obtain ⟨e,go,ue,word,key,charge,next,larger⟩ := make_path B z minus u source.basis source.lit source.width (source.vecs i)
        (by have := source.room; omega) ah source.before (by change a+xs.length*d+d≤kp; omega) source.vpReg ((reg signed (by decide)).trans dp) current pre.cursor
        ((reg Sort.src (by decide)).trans kpR) _ _ _ pre.paid pre.bits
      have payment := make_debit B z minus u hd source.basis source.lit source.width (source.vecs i)
        (by have := source.room; omega) ah source.before (by change a+xs.length*d+d≤kp; omega) source.vpReg ((reg signed (by decide)).trans dp) current pre.cursor
        ((reg Sort.src (by decide)).trans kpR) _ _ _ pre.paid pre.bits
      change 4*(64+15*d+SlideMemory.vectorFee d (zwidth (oriented minus z))+Executed.count (makeKey minus) u) ≤ fee (oriented minus z) at payment
      exact ⟨_,go,ue.mono (key_sub atN),pre.push (oriented minus z) ah (by rw [Nat.add_mul,Nat.one_mul]; omega) ue word key charge next larger,by omega⟩
    have iFit := i.isLt
    obtain ⟨c,plus,bc,first,cp⟩ := each false old (by dsimp [n]; omega) b h.1 h.2 ix
    have nextIndex := (bc 228 (Finset.notMem_union.mpr ⟨(by decide : 228∉keyRegs),fun x => by have := above _ x; omega⟩)).trans ix
    obtain ⟨u,minus,cu,both,cm⟩ := each true (old++[z]) (by simp; dsimp [n]; omega) c (h.1.trans (bc.mono sub)) first nextIndex
    have refs : S (i.val+1)=(old++[z])++[-z] := by
      rw [show S (i.val+1)=signedList (L.take (i.val+1)) from rfl,List.take_succ_eq_append_getElem i.isLt]
      simp only [signedList,old,S,z,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
    refine ⟨_,plus.seq minus,bc.trans cu,⟨h.1.trans ((bc.trans cu).mono sub),refs ▸ both⟩,?_⟩
    change 2*(12+Executed.count (makeKey false) b)≤fee L[i] at cp
    change 2*(12+Executed.count (makeKey true) c)≤fee (-L[i]) at cm
    dsimp only [F]; rw [changeCost i,Executed.seq plus minus]; omega
  let b := v.update 227 0
  have boot : Physical (op (.const 227 0)) v b := Physical.instruction _ _ (by simp [Named.Op.lower])
  have vb : SameOutside {227} v b := (SameOutside.refl _ _).update (by decide : 227∈({227} : Finset ℕ)) _
  have init : I 0 b := ⟨vb.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))),
    fun j => Fin.elim0 j,fun j => Fin.elim0 j,by simp [b,S,signedList],(vb _ (by decide)).trans bits,
    by simpa [S,signedList,cost,peakWidth,widths] using bill.keep vb (by decide) (by decide)⟩
  have free (r : R) (nz : r.val∉keyRegs) : r.val∉W := Finset.notMem_union.mpr ⟨nz,fun x => by have := above _ x; have := r.isLt; omega⟩
  have loopCost := Executed.times_charged F 6 allow (by decide) (by decide) (by decide) (by decide)
    (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable step b init ((vb _ (by decide)).trans base.length)
    ((vb 44 (by decide)).trans base.lit.1) ((vb 45 (by decide)).trans base.lit.2.1)
  obtain ⟨u,run,_,_⟩ := times_path 228 229 count _ L.length I W (by decide) (by decide) (by decide) (by decide)
    (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable (by
      intro j a h ix left one; obtain ⟨e,path,fr,post,_⟩ := step j a h ix left one; exact ⟨e,path,fr,post⟩)
    b init ((vb _ (by decide)).trans base.length) ((vb 44 (by decide)).trans base.lit.1) ((vb 45 (by decide)).trans base.lit.2.1)
  have zeroF : F 0=0 := by simp [F,S,cost,widths,signedList]
  have full : F L.length=cost B (signedList L)/2 := by simp [F,S]
  rw [zeroF,full,Nat.zero_add] at loopCost
  change 2*Executed.count (.seq (op (.const 227 0)) (.seq (times 228 229 count (.seq (makeKey false) (makeKey true))) .skip)) v ≤ _
  rw [Executed.seq boot (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,
    Executed.atom _ v (by simp [Named.Op.lower])]
  have pos := List.length_pos_iff.mpr ne; omega

/-- Both signs are charged in original order, and the per-key test budget is
retained with multiplicity for the scan after the stable sort. -/
theorem keys_and_reserve {m d B L p s vp a v} (base : @Source m d B L p s vp a v) (hd : 0<d) (ne : L≠[])
    (dp : v signed.val=(a : ℤ)) (kpR : v Sort.src.val=(keysAt a d (2*L.length) : ℤ))
    (bits : v bitsMax.val=1) (ops pk : ℕ) (bill : Ledger v ops pk) :
    Executed.count makeKeys v+((signedList L).map testReserve).sum ≤ cost B (signedList L) := by
  have creation := keys_half base hd ne dp kpR bits ops pk bill
  have held := reserve_total B hd (signedList L)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
