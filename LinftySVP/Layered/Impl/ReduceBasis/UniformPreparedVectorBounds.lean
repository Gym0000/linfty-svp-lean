import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVSliceCopy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

theorem getZIn (dst base i : R) (p j T X : ℕ) (z : ℤ) (cap : 257≤T)
    (layout : p=0 ∨ 257<p ∧ p+j<T) (addrW : T.size≤X) (zw : bits z≤X) :
    FragmentIn (getZ dst base i) (insert dst.val (locals 50))
      (fun m => m base.val=(p:ℤ) ∧ m i.val=(j:ℤ) ∧ (if p=0 then 0 else m (p+j))=z)
      (fun v => v dst.val=z) ⟨4,T,X⟩ := by
  apply runWithSpec (fun m h => by
    obtain ⟨v,ref,fr,out⟩ := getZ_path dst base i m p j (layout.imp id And.left) h.1 h.2.1
    exact ⟨v,ref,fr,out.trans h.2.2⟩)
  rintro w fit m ⟨ptr,ix,data⟩
  have room := cap.trans fit.1
  have dl := dst.isLt.trans room
  have zW : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  rcases layout with rfl|⟨hi,endAt⟩
  · have leaf : safeOp w m ((Named.Op.const dst 0).lower bank 0) := by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,dl,zW]
    exact ⟨_,_,Steps.ifFalse (ptr ▸ (by decide : ¬0<(0:ℤ))) room (ptr ▸ zW)
      (Steps.atom _ (by simp [Named.Op.lower]) leaf),le_rfl⟩
  · let os : Ops := [.add addr base i,.load dst addr]
    have atP : ((p:ℤ)+j).toNat=p+j := by omega
    have rd (n : ℕ) (hn : n≤T) : bits (n:ℤ) ≤ (w.env 0).width := (Nat.size_le_size hn).trans (addrW.trans fit.2)
    have ad : bits ((p:ℤ)+j) ≤ (w.env 0).width := by simpa only [Nat.cast_add] using rd (p+j) endAt.le
    have rg (q : R) := q.isLt.trans room
    have safe : safeBlock w os m := by
      simp [os,addr,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
        ptr,ix,atP,show p+j≠48 by omega,(by simpa [show p≠0 by omega] using data),zw.trans fit.2,ad,rg base,rg i,dl,
        show addressBits p ≤ _ from rd p (by omega),show addressBits j ≤ _ from rd j (by omega)]
      have top := fit.1
      change T≤w.hi at top
      omega
    exact ⟨_,_,Steps.ifTrue (ptr ▸ (by positivity : 0<(p:ℤ))) room (ptr ▸ rd p (by omega)) (Steps.block os safe),
      by change 3 ≤ 4; decide⟩

theorem setZIn (base i src : R) (p j T X : ℕ) (z : ℤ) (cap : 257≤T) (endAt : p+j<T)
    (addrW : T.size≤X) (zw : bits z≤X) (no : src.val≠48) :
    FragmentIn (setZ base i src) {48,p+j} (fun v => v base.val=(p:ℤ) ∧ v i.val=(j:ℤ) ∧ v src.val=z)
      (fun v => v (p+j)=z) ⟨2,T,X⟩ := by
  apply flatWithSpec _ (fun v h => setZ_path base i src v p j z h.1 h.2.1 h.2.2 no)
  rintro w top wide v ⟨ptr,ix,data⟩
  have rd (n : ℕ) (hn : n≤T) : bits (n:ℤ) ≤ (w.env 0).width := (Nat.size_le_size hn).trans (addrW.trans wide)
  have rg (q : R) := q.isLt.trans (cap.trans top)
  have ad : bits ((p:ℤ)+j) ≤ (w.env 0).width := by simpa only [Nat.cast_add] using rd (p+j) endAt.le
  simp [addr,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,
    ptr,ix,data,no,rg base,rg i,rg src,(by omega),zw.trans wide,ad,show addressBits p ≤ _ from rd p (by omega),
    show addressBits j ≤ _ from rd j (by omega)] <;> omega

/-- General length register for the real source-prefix copy used by the
snoc step. Null vectors and disjoint source arrays are both covered. -/
theorem copyPrefixIn {d} (len dst src : R) (p q T X : ℕ) (x : Coeff d) (hi : 257<p)
    (lh : 120≤len.val) (dh : 120≤dst.val) (sh : 120 ≤ src.val)
    (apart : q=0 ∨ q+d≤p ∨ p+d≤q) (srcRoom : q=0 ∨ q+d≤T) (dstRoom : p+d≤T)
    (addrW : T.size≤X) (valW : ∀ i, bits (x i)≤X) :
    FragmentIn (MV.times 116 117 len (seqs [getZ 118 src 116,setZ dst 116 118]))
      (vecTemps ∪ words p d)
      (fun v => v dst.val=(p:ℤ) ∧ v src.val=(q:ℤ) ∧ v len.val=(d:ℤ) ∧ Literals v ∧ CoeffAt v q x)
      (fun u => CoeffAt u p x) ⟨SlideMeasure.cost d 6,T,X⟩ := by
  apply runWithSpec (fun v h => prefixCopy_path len dst src p q x v hi dh sh lh h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 apart)
  rintro w fit v ⟨dest,source,n,lit,data⟩
  let low := insert (118 : ℕ) (locals 50)
  let D := vecTemps ∪ words p d
  let W := low ∪ words p d
  let Inv (_ : ℕ) (a : Memory) := SameOutside D v a
  have wd : W ⊆ D := Finset.union_subset_union (by decide : low ⊆ vecTemps) (by rfl)
  have stay (j : ℕ) {a b : Memory} (fr : SameOutside (cursors 116 117) a b) (h : Inv j a) : Inv j b :=
    h.trans (fr.mono ((by decide : cursors 116 117 ⊆ vecTemps).trans Finset.subset_union_left))
  have reg {a} (f : SameOutside D v a) (r : R) (rh : 120≤r.val) : a r.val=v r.val :=
    f _ (by have := r.isLt; simp [D,vecTemps,locals,words,show ctl=256 from rfl]; omega)
  have free (r : R) (no : r.val∉low) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  have cap : 257 ≤ T := by omega
  have oneW : 1 ≤ X := (Nat.size_le_size (by omega : 1≤T)).trans addrW
  have dW := (Nat.size_le_size (by omega : d≤T)).trans addrW
  have loop := FragmentIn.times 116 117 len _ d 6 T X Inv W (by decide) (by change 116≠len.val; omega)
    (by decide) (by decide) (free 116 (by decide)) (free 117 (by decide)) (free 45 (by decide)) stay cap (max_le oneW dW) (by
      intro j win bounds a pre
      obtain ⟨fr,ix,_,_⟩ := pre
      have layout : q=0 ∨ 257<q ∧ q+j.val<T := by
        rcases data with ⟨h,_⟩|⟨high,_⟩
        · exact Or.inl h
        · exact Or.inr ⟨high,by rcases srcRoom with h|h <;> omega⟩
      have val : (if q=0 then 0 else a (q+j.val))=x j := by
        rcases data with ⟨rfl,rfl⟩|⟨qh,read⟩
        · simp
        · have keep : q+j.val ∉ D := by
            rcases apart with z|sep|sep <;> simp [D,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
          simp [show q≠0 by omega,(fr _ keep).trans (read j)]
      obtain ⟨b,k,get,hk,ab,read⟩ := getZIn 118 src 116 q j.val T X (x j) cap layout addrW (valW j) win bounds a
        ⟨(reg fr src sh).trans source,ix,val⟩
      obtain ⟨c,l,set,hl,bc,_⟩ := setZIn dst 116 118 p j.val T X (x j) cap (by omega) addrW (valW j)
        (by decide) win bounds b ⟨(ab _ (by have := dst.isLt; simp [locals,show ctl=256 from rfl]; omega)).trans
        ((reg fr dst dh).trans dest),(ab _ (by decide)).trans ix,read⟩
      have f : SameOutside W a c := (ab.mono Finset.subset_union_left).trans (bc.mono (by
        intro i h; rcases Finset.mem_insert.mp h with rfl|h
        · exact Finset.mem_union_left _ (by decide)
        · obtain rfl := Finset.mem_singleton.mp h
          exact Finset.mem_union_right _ (by simp [words,j.isLt])))
      refine ⟨_,_,get.seq (set.seq (Steps.skip _ _)),?_,f,fr.trans (f.mono wd)⟩
      change k≤4 at hk
      change l≤2 at hl
      change k+(l+0) ≤ 6
      omega)
  obtain ⟨b,k,path,fee,_⟩ := loop w fit v ⟨SameOutside.refl _ _,n,lit.1,lit.2.1⟩
  exact ⟨b,k,path,fee⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
