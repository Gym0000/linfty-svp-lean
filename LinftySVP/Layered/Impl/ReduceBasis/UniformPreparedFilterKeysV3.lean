import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedMakeKey
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterComposition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Filter (signedList keysAt deltaAt endAt buildWrites buildRegs keyHeap keyRegs Prefix oriented)
set_option maxRecDepth 12000

private def beforeKey {d} (L : List (Coeff d)) (i : Fin L.length) (minus : Bool) :=
  let xs := signedList (L.take i.val)
  if minus then xs++[L[i]] else xs

private noncomputable def itemKeySteps {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ)
    (i : Fin L.length) (minus : Bool) :=
  let xs := beforeKey L i minus
  makeSteps B L[i] minus (ops+Filter.cost B xs) (max pk (Filter.peakWidth B xs))

noncomputable def keysFee {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ) :=
  Finset.univ.sup (fun i : Fin L.length => itemKeySteps B L ops pk i false + itemKeySteps B L ops pk i true)

private noncomputable def itemKeyWords {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ)
    (ib : Fin L.length × Bool) :=
  let xs := beforeKey L ib.1 ib.2
  makeWords B L[ib.1] ib.2 xs.length (ops+Filter.cost B xs) (max pk (Filter.peakWidth B xs)) (Filter.keyBits B xs)

noncomputable def keysWords {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ) :=
  max (max 1 L.length.size) (Finset.univ.sup (itemKeyWords B L ops pk))

noncomputable def keysBudget {m d} (B : Mat m d) (L : List (Coeff d)) (ops pk T : ℕ) : Budget :=
  ⟨1+SlideMeasure.cost L.length (keysFee B L ops pk),T,keysWords B L ops pk+T.size⟩

theorem filterKeysIn {m d p s vp a T : ℕ} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ) (hm : m≤T) (hd : d≤T)
    (hs : s≤T) (endFits : endAt a d (2*L.length)≤T) :
    let n := 2*L.length
    FragmentIn Filter.makeKeys (buildWrites a d n)
      (fun v => Filter.Source B L p s vp a v ∧ v Filter.signed.val=(a:ℤ) ∧ v Sort.src.val=(keysAt a d n:ℤ) ∧
        v Filter.bitsMax.val=1 ∧ Ledger v ops pk)
      (Prefix B a (keysAt a d n) ops pk (signedList L)) (keysBudget B L ops pk T) := by
  intro n
  rintro w fit v ⟨base,dp,kpR,bits,bill⟩
  let kp := keysAt a d n
  let D := buildWrites a d n
  let W := keyRegs ∪ keyHeap a d n
  let X := keysWords B L ops pk+T.size
  have addrW : T.size≤X := Nat.le_add_left ..
  have high := base.high
  have ah : 257<a := by have := base.room; omega
  have kh : a+n*d≤kp := Nat.le_add_right ..
  have room : kp+3*n≤T := by
    refine le_trans ?_ endFits
    change kp+3*n≤endAt a d n
    dsimp [kp,endAt,Filter.afterKeys,Filter.auxAt]; omega
  obtain ⟨bankCap,card⟩ : 257≤T ∧ n≤T := by omega
  have above (i : ℕ) (hit : i∈keyHeap a d n) : a≤ i := by
    rcases Finset.mem_union.mp hit with f|g
    · exact (Finset.mem_Ico.mp f).1
    · have lo := (Finset.mem_Ico.mp g).1; change kp≤ i at lo; omega
  let S (i : ℕ) := signedList (L.take i)
  let Inv (i : ℕ) (u : Memory) := SameOutside D v u ∧ Prefix B a kp ops pk (S i) u
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable (i : ℕ) {b c : Memory} (fr : SameOutside (cursors 228 229) b c) (h : Inv i b) : Inv i c :=
    ⟨h.1.trans (fr.mono ctr),h.2.keepBank fr ah (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have free (r : R) (nz : r.val∉keyRegs) : r.val∉W := Finset.notMem_union.mpr ⟨nz,fun x => by have := above _ x; have := r.isLt; omega⟩
  have budget : max 1 L.length.size≤X := (le_max_left ..).trans (Nat.le_add_right .. : keysWords B L ops pk≤X)
  have loop := FragmentIn.times 228 229 count (.seq (Filter.makeKey false) (Filter.makeKey true)) L.length (keysFee B L ops pk) T X Inv W
    (by decide) (by decide) (by decide) (by decide) (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable bankCap budget (by
      intro i win cap b pre
      obtain ⟨h,ix,_,_⟩ := pre
      let old := S i.val
      let z := L[i]
      have length : old.length=2*i.val := by simp [old,S,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
      have one (minus : Bool) (xs : List (Coeff d)) (eqxs : xs=beforeKey L i minus) (atN : xs.length<n) (u : Memory)
          (start : SameOutside D v u) (pre : Prefix B a kp ops pk xs u) (current : u 228=(i.val:ℤ)) :
          ∃ e k, Steps win (Filter.makeKey minus) u e k ∧ k≤ itemKeySteps B L ops pk i minus ∧
            SameOutside W u e ∧ Prefix B a kp ops pk (xs++[oriented minus z]) e := by
        have source := base.run_keep start (by decide) (by decide) above
        have reg (j : R) (f : j.val∉buildRegs) := start j.val (Finset.notMem_union.mpr ⟨f,fun h => by have := above _ h; have := j.isLt; omega⟩)
        have ll := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
        have jj := Nat.mul_le_mul_right d (Nat.succ_le_of_lt atN)
        rw [Nat.succ_mul] at ll jj
        have price : itemKeyWords B L ops pk (i,minus)≤X :=
          (Finset.le_sup (s := Finset.univ) (f := itemKeyWords B L ops pk) (Finset.mem_univ (i,minus))).trans
            ((le_max_right ..).trans (Nat.le_add_right .. : keysWords B L ops pk≤X))
        have paid : makeWords B z minus xs.length (ops+Filter.cost B xs) (max pk (Filter.peakWidth B xs)) (Filter.keyBits B xs)≤X :=
          eqxs ▸ price
        obtain ⟨e,k,go,fee,ue,word,key,charge,next,larger⟩ := makeKeyIn B z minus _ _ _ (by have := source.room; omega) ah source.before
          (by change a+xs.length*d+d≤kp; omega) (by change kp+3*xs.length+3≤T; omega) hm hd hs
          (by dsimp [n] at card; omega) (by omega) addrW paid win cap u ⟨source.basis,source.lit,source.width,source.vecs i,
            source.vpReg,(reg Filter.signed (by decide)).trans dp,current,pre.cursor,(reg Sort.src (by decide)).trans kpR,pre.bits,pre.paid⟩
        refine ⟨_,_,go,?_,ue.mono (Filter.key_sub atN),pre.push (oriented minus z) ah (by rw [Nat.add_mul,Nat.one_mul]; omega) ue word key charge next larger⟩
        simpa only [itemKeySteps,← eqxs] using fee
      obtain ⟨c,k,plus,pf,bc,first⟩ := one false old rfl (by dsimp [n]; omega) b h.1 h.2 ix
      have nextIndex := (bc 228 (Finset.notMem_union.mpr ⟨(by decide : 228∉keyRegs),fun x => by have := above _ x; omega⟩)).trans ix
      obtain ⟨u,j,minus,mf,cu,both⟩ := one true (old++[z]) rfl (by simp; dsimp [n]; omega) c (h.1.trans (bc.mono sub)) first nextIndex
      have refs : S (i.val+1)=(old++[z])++[-z] := by
        rw [show S (i.val+1)=signedList (L.take (i.val+1)) from rfl,List.take_succ_eq_append_getElem i.isLt]
        simp only [signedList,old,S,z,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] <;> rfl
      exact ⟨_,_,plus.seq minus,(Nat.add_le_add pf mf).trans (Finset.le_sup (s := Finset.univ)
        (f := fun i => itemKeySteps B L ops pk i false+itemKeySteps B L ops pk i true) (Finset.mem_univ i)),
        bc.trans cu,h.1.trans ((bc.trans cu).mono sub),refs ▸ both⟩)
  let b := v.update 227 0
  have boot : Steps w (op (.const 227 0)) v b 1 :=
    constStep 227 0 (bankCap.trans fit.1) (Nat.zero_le _)
  have vb : SameOutside {227} v b := (SameOutside.refl _ _).update (by decide : 227∈({227}:Finset ℕ)) _
  have init : Inv 0 b := ⟨vb.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))),
    fun j => Fin.elim0 j,fun j => Fin.elim0 j,by simp [b,S,signedList],(vb _ (by decide)).trans bits,
    by simpa [S,signedList,Filter.cost,Filter.peakWidth,Filter.widths] using bill.keep vb (by decide) (by decide)⟩
  obtain ⟨u,k,path,fee,_,out⟩ := loop w fit b ⟨init,(vb _ (by decide)).trans base.length,
    (vb _ (by decide)).trans base.lit.1,(vb _ (by decide)).trans base.lit.2.1⟩
  refine ⟨_,_,boot.seq (path.seq (Steps.skip _ _)),?_,out.1,by simpa [S] using out.2⟩
  change k≤SlideMeasure.cost L.length (keysFee B L ops pk) at fee
  change 1+(k+0)≤1+SlideMeasure.cost L.length (keysFee B L ops pk)
  omega

theorem filterKeysResource {m d p s vp a T : ℕ} (B : Mat m d) (L : List (Coeff d)) (ops pk : ℕ)
    (hm : m≤T) (hd : d≤T) (hs : s≤T) (space : endAt a d (2*L.length)≤T) :
    FilterKeysResource B L p s vp a ops pk (keysBudget B L ops pk T) :=
  ⟨_,(filterKeysIn B L ops pk hm hd hs space).weaken (fun _ => id) (fun _ _ => trivial)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
