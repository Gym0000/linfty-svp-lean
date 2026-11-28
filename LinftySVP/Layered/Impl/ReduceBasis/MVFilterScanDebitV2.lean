import LinftySVP.Layered.Impl.ReduceBasis.MVFilterScan
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeysLedgerV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMembersLedgerV2

/-! The accepting scan of `filterFacets` after the stable sort. Each sorted
key pays its own control from the reserve set aside when the same signed key
was created, and its member tests from the model's member fold. The sort only
permutes the keys, so the reserves are spent with the same multiplicity. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 12000

/-- The positive branch of one key test at its actual count. -/
theorem positive_count {m d p s bp zp dp : ℕ} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (v : Memory)
    (mat : BasisAt B p s v) (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ct : v number.val=(vs.length : ℤ)) (cand : v vec.val=(zp : ℤ)) (diffP : v diff.val=(dp : ℤ))
    (zH : 257<zp) (data : CoeffAt v zp z) (old : Packed v bp vs) (zBefore : zp+d≤dp) (above : dp+d+d≤bp)
    (wbV : v wb.val=(width B : ℤ)) (ref : Rational.Pair v key.val q) (ops pk : ℕ) (cash : Ledger v ops pk) :
    Executed.count (seqs positiveParts) v ≤
      SlideMemory.vectorFee d (zwidth z)+(vs.foldlM (compareMember B (q,z)) true).localOps+(14+11*d) := by
  let t := vs.foldlM (compareMember B (q,z)) true
  obtain ⟨a,measure,va,width⟩ := coeffWidth_path vec widthZ zp z v (by decide) (by decide) (by decide) (by decide) lit mat.columns cand data
  have cw := coeffWidth_count vec widthZ zp z v (by decide) (by decide) (by decide) (by decide) lit mat.columns cand data
  let e := a.update 139 1
  have on : Physical (op (.const keep 1)) a e := Physical.instruction _ _ (by simp [Named.Op.lower])
  let T := insert widthZ.val (locals 67)∪({139} : Finset ℕ)
  have ve : SameOutside T v e := (va.mono Finset.subset_union_left).update (Finset.mem_union_right _ (by decide) : 139∈T) 1
  have early : SameOutside {139} a e := (SameOutside.refl _ _).update (by decide : 139∈({139} : Finset ℕ)) 1
  have packed := old.keep ve (by
    intro i hit; have lo := (Finset.mem_Ico.mp hit).1
    exact fun w => by have := (Finset.mem_Ico.mp ((show T⊆Face.bankArea by decide) w)).2; omega)
  have matE := mat.keepBank ve (by decide) (by decide)
  have litE := local_literals (ve.mono (by decide : T⊆locals 141)) lit
  have flagE : e keep.val=1 := by simp [e,keep]
  obtain ⟨f,loop,ef,keepF,_⟩ := members_path B z q vs e matE before hi litE
    ((ve _ (by decide)).trans acceptedP) ((ve _ (by decide)).trans ct) ((ve _ (by decide)).trans cand) ((ve _ (by decide)).trans diffP)
    zH (data.keep (by decide : 256≤257) (ve.mono (by decide))) packed zBefore (by omega) ((ve _ (by decide)).trans wbV)
    ((early _ (by decide)).trans width) (keepPair ve (by decide) (by decide) ref) flagE ops pk (cash.keep ve (by decide) (by decide))
  have mc := members_debit B z q vs e matE before hi litE
    ((ve _ (by decide)).trans acceptedP) ((ve _ (by decide)).trans ct) ((ve _ (by decide)).trans cand) ((ve _ (by decide)).trans diffP)
    zH (data.keep (by decide : 256≤257) (ve.mono (by decide))) packed zBefore (by omega) ((ve _ (by decide)).trans wbV)
    ((early _ (by decide)).trans width) (keepPair ve (by decide) (by decide) ref) flagE ops pk (cash.keep ve (by decide) (by decide))
  let R₁ := T∪membersRegs
  have vf : SameOutside (R₁∪words dp d) v f := (ve.mono ((show T⊆R₁ by decide).trans Finset.subset_union_left)).trans
    (ef.mono (Finset.union_subset_union (by decide : membersRegs⊆R₁) (by rfl)))
  have regs (r : R) (free : r.val∉R₁) := vf r.val (Finset.notMem_union.mpr ⟨free,fun x => by have := r.isLt; have := (Finset.mem_Ico.mp x).1; omega⟩)
  have safe (i : ℕ) (high : 257 < i) (out : i<dp ∨ dp+d≤ i) : i∉R₁∪words dp d := Finset.notMem_union.mpr
    ⟨fun h => by have := (Finset.mem_Ico.mp ((show R₁⊆Face.bankArea by decide) h)).2; omega,
      fun h => by have := Finset.mem_Ico.mp h; omega⟩
  have rest := old.keep vf (by intro i hit; have lo := (Finset.mem_Ico.mp hit).1; exact safe i (by omega) (Or.inr (by omega)))
  have raw := data.untouched vf (by intro i; exact safe _ (by omega) (Or.inl (by have := i.isLt; omega)))
  have litF : Literals f := ⟨(regs 44 (by decide)).trans lit.1,(regs 45 (by decide)).trans lit.2.1,(regs 46 (by decide)).trans lit.2.2⟩
  obtain ⟨b,saving,_⟩ := save_path f z vs t.out keepF ((regs accepted (by decide)).trans acceptedP)
    ((regs number (by decide)).trans ct) ((regs vec (by decide)).trans cand) (by omega) (by omega) (by omega)
    ((regs rank (by decide)).trans mat.columns) litF rest raw
  have sc := save_count f z t.out keepF ((regs accepted (by decide)).trans acceptedP) ((regs vec (by decide)).trans cand)
    (by omega) (by omega) (by omega) ((regs rank (by decide)).trans mat.columns) litF raw
  have tail := saving.seq (Physical.skip _)
  have mid := loop.seq tail
  have upper := on.seq mid
  change Executed.count (.seq (coeffWidth vec widthZ) (.seq (op (.const keep 1)) (.seq (times 211 212 number testMember)
    (.seq (.ifPos keep save .skip) .skip)))) v ≤ _
  rw [Executed.seq measure upper,Executed.seq on mid,Executed.seq loop tail,Executed.seq saving (Physical.skip _),Executed.skip,
    Executed.atom _ a (by simp [Named.Op.lower])]
  have eqW : t.work=t.localOps := by simp [Run.work,t,member_calls]
  change _ ≤ t.work+5 at mc
  rw [eqW] at mc
  change _ ≤ _+t.localOps+_
  omega

/-- One sorted key: the eight read instructions, the guard and the positive
branch fit in its reserve together with the five loop-counter instructions. -/
theorem testKey_count {m d p s bp kp i dp : ℕ} (B : Mat m d) (vs : List (Coeff d)) (t : Tag d) (v : Memory)
    (mat : BasisAt B p s v) (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ct : v number.val=(vs.length : ℤ)) (keys : v Sort.src.val=(kp : ℤ)) (ix : v 228=(i : ℤ))
    (kH : 257<kp) (keyVal : Sort.Record v (Sort.atRecord kp i) t.key) (diffP : v diff.val=(dp : ℤ))
    (zH : 257<t.ptr) (data : CoeffAt v t.ptr t.coeff) (old : Packed v bp vs) (zBefore : t.ptr+d≤dp) (above : dp+d+d≤bp)
    (wbV : v wb.val=(width B : ℤ)) (positive : 0≤t.score) (ops pk : ℕ) (cash : Ledger v ops pk) :
    Executed.count testKey v+5 ≤ testReserve t.coeff+(acceptKey B vs t.value).localOps := by
  obtain ⟨e,read,ve,val,ptr⟩ := key_read_path v t.score kH keyVal keys ix lit
  have rc : Executed.count (seqs readParts) v ≤ 8 := Executed.straight_bound read (by rfl)
  have packed := old.keep ve (by
    intro j hit; have lo := (Finset.mem_Ico.mp hit).1; exact fun x => by
      have := (Finset.mem_Ico.mp ((show readRegs⊆Face.bankArea by decide) x)).2; omega)
  have num := val.num
  have split {u} (br : Physical (.ifPos key (seqs positiveParts) .skip) e u) :
      Executed.count testKey v=Executed.count (seqs readParts) v+Executed.count (.ifPos key (seqs positiveParts) .skip) e := by
    have whole := Executed.append_count (xs := readParts) (ys := [.ifPos key (seqs positiveParts) .skip]) read (br.seq (Physical.skip _))
    have last : Executed.count (seqs [.ifPos key (seqs positiveParts) .skip]) e=
        Executed.count (.ifPos key (seqs positiveParts) .skip) e := by
      change Executed.count (.seq (.ifPos key (seqs positiveParts) .skip) .skip) e=_
      rw [Executed.seq br (Physical.skip _),Executed.skip,Nat.add_zero]
    rw [last] at whole
    exact whole
  unfold testReserve
  by_cases zero : t.score=0
  · have off : ¬0 < e key.val := by simp [num,zero]
    have br := Physical.no (r := key) (a := seqs positiveParts) off (Physical.skip e)
    rw [split br,Executed.no off (Physical.skip e),Executed.skip]
    omega
  · have on : 0 < e key.val := num ▸ Rat.num_pos.mpr (lt_of_le_of_ne positive (Ne.symm zero))
    have matE := mat.keepBank ve (by decide) (by decide)
    have litE := local_literals (ve.mono (by decide : readRegs⊆locals 222)) lit
    have zE := data.keep (by decide : 256≤257) (ve.mono (by decide))
    obtain ⟨u,pos,_⟩ := positive_path B t.coeff t.score vs e matE before hi litE ((ve _ (by decide)).trans acceptedP)
      ((ve _ (by decide)).trans ct) ptr ((ve _ (by decide)).trans diffP) zH zE packed zBefore above
      ((ve _ (by decide)).trans wbV) val ops pk (cash.keep ve (by decide) (by decide))
    have pc := positive_count B t.coeff t.score vs e matE before hi litE ((ve _ (by decide)).trans acceptedP)
      ((ve _ (by decide)).trans ct) ptr ((ve _ (by decide)).trans diffP) zH zE packed zBefore above
      ((ve _ (by decide)).trans wbV) val ops pk (cash.keep ve (by decide) (by decide))
    have eq : (acceptKey B vs t.value).localOps=(vs.foldlM (compareMember B (t.score,t.coeff)) true).localOps := by
      simp [acceptKey,Tag.value,zero,Bind.bind,Pure.pure,paid]
    rw [split (Physical.yes (r := key) (b := .skip) on pos),Executed.yes on pos,eq]
    omega

/-- The stable sort permutes the signed keys, so the per-key reserves sum to
the same total in either order. -/
theorem sorted_reserve {m d} (B : Mat m d) (a : ℕ) (S : List (Coeff d)) :
    ((inOrder B a S).map fun x => testReserve x.coeff).sum=(S.map testReserve).sum := by
  have perm : (inOrder B a S).Perm (tags B a S) := List.mergeSort_perm _ _
  rw [(perm.map (fun x => testReserve x.coeff)).sum_eq]
  have h : (tags B a S).map (fun x => testReserve x.coeff)=((tags B a S).map Tag.value).map (fun k => testReserve k.2) := by
    simp [List.map_map,Function.comp_def,Tag.value]
  rw [h,tags_values,List.map_map]
  rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
