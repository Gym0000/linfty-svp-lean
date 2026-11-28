import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeysShape

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 11000

def keyHeap (a d n : ℕ) := words a (n*d) ∪ words (keysAt a d n) (3*n)
def buildRegs := cursors 228 229 ∪ keyRegs
def buildWrites (a d n : ℕ) := buildRegs∪keyHeap a d n

theorem key_sub {a d n j : ℕ} (idx : j<n) :
    keyWrites (a+j*d) d (Sort.atRecord (keysAt a d n) j) ⊆ keyRegs∪keyHeap a d n := by
  have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt idx)
  rw [Nat.succ_mul] at bound
  apply Finset.union_subset_union (by rfl)
  apply Finset.union_subset_union <;> intro i hit <;> simp [words,Sort.atRecord] at hit ⊢ <;> omega

theorem Source.run_keep {m d B L p s vp a v u K H} (base : @Source m d B L p s vp a v) (f : SameOutside (K∪H) v u)
    (bank : K⊆Face.bankArea) (ports : ∀ i∈({44,45,46,152,160,161,162,164,166,167} : Finset ℕ),i∉K)
    (above : ∀ i∈H,a ≤ i) : Source B L p s vp a u := by
  have hi : 257<a := base.high.trans_le ((Nat.le_add_right vp (L.length*d)).trans base.room)
  have reg (i : R) (low : i.val∉K) := f i.val (Finset.notMem_union.mpr ⟨low,fun x => by have := i.isLt; have := above _ x; omega⟩)
  refine ⟨Height.keep_basis_below base.basis base.before hi f bank (by intro k h; exact ports k ((by decide : ({160,161,162,164} : Finset ℕ)⊆{44,45,46,152,160,161,162,164,166,167}) h)) above,
    base.before,base.vecs.keep f ?_,base.high,base.room,(reg facets (ports _ (by decide))).trans base.vpReg,(reg count (ports _ (by decide))).trans base.length,
    (reg wb (ports _ (by decide))).trans base.width,(reg 44 (ports _ (by decide))).trans base.lit.1,(reg 45 (ports _ (by decide))).trans base.lit.2.1,
    (reg 46 (ports _ (by decide))).trans base.lit.2.2⟩
  intro i hit
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit
  exact Finset.notMem_union.mpr ⟨fun x => by have t := (Finset.mem_Ico.mp (bank x)).2; have := base.high; omega,
    fun x => by have := above _ x; have := base.room; omega⟩

theorem keys_path {m d B L p s vp a v} (base : @Source m d B L p s vp a v) (dp : v signed.val=(a : ℤ))
    (kpR : v Sort.src.val=(keysAt a d (2*L.length) : ℤ)) (bits : v bitsMax.val=1) (ops pk : ℕ) (bill : Ledger v ops pk) :
    let n := 2*L.length
    ∃ u, Physical makeKeys v u ∧ SameOutside (buildWrites a d n) v u ∧ Prefix B a (keysAt a d n) ops pk (signedList L) u := by
  intro n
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
  let I (i : ℕ) (u : Memory) := SameOutside D v u ∧ Prefix B a kp ops pk (S i) u
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable (i : ℕ) {b c : Memory} (fr : SameOutside (cursors 228 229) b c) (h : I i b) : I i c :=
    ⟨h.1.trans (fr.mono ctr),h.2.keepBank fr ah (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have step (i : Fin L.length) (b : Memory) (h : I i.val b) (ix : b 228=(i.val : ℤ))
      (_ : b 229=((L.length-i.val : ℕ) : ℤ)) (_ : b 45=1) : ∃ u, Physical (.seq (makeKey false) (makeKey true)) b u ∧ SameOutside W b u ∧ I (i.val+1) u := by
    let old := S i.val
    let z := L[i]
    have length : old.length=2*i.val := by simp [old,S,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    have each (minus : Bool) (xs : List (Coeff d)) (atN : xs.length<n) (u : Memory) (start : SameOutside D v u)
        (pre : Prefix B a kp ops pk xs u) (current : u 228=(i.val : ℤ)) :
        ∃ e, Physical (makeKey minus) u e ∧ SameOutside W u e ∧ Prefix B a kp ops pk (xs++[oriented minus z]) e := by
      have source := base.run_keep start (by decide) (by decide) above
      have reg (j : R) (free : j.val∉buildRegs) := start j.val (Finset.notMem_union.mpr ⟨free,fun h => by have := above _ h; have := j.isLt; omega⟩)
      have ll := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
      have jj := Nat.mul_le_mul_right d (Nat.succ_le_of_lt atN)
      rw [Nat.succ_mul] at ll jj
      obtain ⟨e,go,ue,word,key,charge,next,larger⟩ := make_path B z minus u source.basis source.lit source.width (source.vecs i)
        (by have := source.room; omega) ah source.before (by change a+xs.length*d+d≤kp; omega) source.vpReg ((reg signed (by decide)).trans dp) current pre.cursor
        ((reg Sort.src (by decide)).trans kpR) _ _ _ pre.paid pre.bits
      exact ⟨_,go,ue.mono (key_sub atN),pre.push (oriented minus z) ah (by rw [Nat.add_mul,Nat.one_mul]; omega) ue word key charge next larger⟩
    have iFit := i.isLt
    obtain ⟨c,plus,bc,first⟩ := each false old (by dsimp [n]; omega) b h.1 h.2 ix
    have nextIndex := (bc 228 (Finset.notMem_union.mpr ⟨(by decide : 228∉keyRegs),fun x => by have := above _ x; omega⟩)).trans ix
    obtain ⟨u,minus,cu,both⟩ := each true (old++[z]) (by simp; dsimp [n]; omega) c (h.1.trans (bc.mono sub)) first nextIndex
    have refs : S (i.val+1)=(old++[z])++[-z] := by
      rw [show S (i.val+1)=signedList (L.take (i.val+1)) from rfl,List.take_succ_eq_append_getElem i.isLt]
      simp only [signedList,old,S,z,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
    exact ⟨_,plus.seq minus,bc.trans cu,h.1.trans ((bc.trans cu).mono sub),refs ▸ both⟩
  let b := v.update 227 0
  have boot : Physical (op (.const 227 0)) v b := Physical.instruction _ _ (by simp [Named.Op.lower])
  have vb : SameOutside {227} v b := (SameOutside.refl _ _).update (by decide : 227∈({227} : Finset ℕ)) _
  have init : I 0 b := ⟨vb.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))),
    fun j => Fin.elim0 j,fun j => Fin.elim0 j,by simp [b,S,signedList],(vb _ (by decide)).trans bits,
    by simpa [S,signedList,cost,peakWidth,widths] using bill.keep vb (by decide) (by decide)⟩
  have free (r : R) (nz : r.val∉keyRegs) : r.val∉W := Finset.notMem_union.mpr ⟨nz,fun x => by have := above _ x; have := r.isLt; omega⟩
  obtain ⟨u,run,_,out⟩ := times_path 228 229 count _ L.length I W (by decide) (by decide) (by decide) (by decide)
    (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable step b init ((vb _ (by decide)).trans base.length)
    ((vb _ (by decide)).trans base.lit.1) ((vb _ (by decide)).trans base.lit.2.1)
  exact ⟨u,boot.seq (run.seq (Physical.skip _)),out.1,by simpa [S] using out.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
