import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterMembers
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterKeyAccess

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000

noncomputable def testWords {m d} (B : Mat m d) (vs : List (Coeff d)) (key : Filter.Scored d) (ops pk : ℕ) :=
  max (max (UniformPreparedScore.wq key.1) (coeffWords key.2))
    (max (membersWords B key.2 key.1 vs ops pk) (max (max 1 vs.length.size) (zwidth key.2)))

structure PositiveIn {m d} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (p s bp zp dp ops pk : ℕ)
    (v : Memory) : Prop where
  mat : BasisAt B p s v
  lit : Literals v
  accepted : v Filter.accepted.val=(bp:ℤ)
  count : v Filter.number.val=(vs.length:ℤ)
  cand : v Filter.vec.val=(zp:ℤ)
  diff : v Filter.diff.val=(dp:ℤ)
  coeff : CoeffAt v zp z
  current : Packed v bp vs
  width : v wb.val=(C5.width B:ℤ)
  ref : Rational.Pair v Filter.key.val q
  cash : Ledger v ops pk

theorem positiveRun {m d p s bp zp dp T X : ℕ} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (ops pk : ℕ)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (zH : 257<zp)
    (zs : zp+d≤dp) (above : dp+d+d≤bp) (endAt : bp+vs.length*d≤T)
    (hm : m≤T) (hd : d≤T) (hs : s≤T) (lenT : vs.length≤T) (aw : T.size≤X) (wide : testWords B vs (q,z) ops pk≤X)
    (w : Window) (cap : T≤w.hi) (allowed : X≤(w.env 0).width) (v : Memory) (h : PositiveIn B z q vs p s bp zp dp ops pk v) :
    ∃ out k, Steps w (seqs Filter.positiveParts) v out k := by
  let t := vs.foldlM (Filter.compareMember B (q,z)) true
  change max (max (UniformPreparedScore.wq q) (coeffWords z)) (max (membersWords B z q vs ops pk)
    (max (max 1 vs.length.size) (zwidth z)))≤X at wide
  have bankCap : 257≤T := by omega
  obtain ⟨a,k,measure,_,va,width⟩ := coeffWidthIn Filter.vec Filter.widthZ zp T X z (by decide) (by decide) (by decide) (by decide)
    bankCap (Or.inr (by omega)) aw (by omega) w ⟨cap,allowed⟩ v ⟨h.lit,h.mat.columns,h.cand,h.coeff⟩
  let e := a.update 139 1
  have on : Steps w (op (.const Filter.keep 1)) a e 1 :=
    constStep Filter.keep 1 (bankCap.trans cap) ((by omega : 1≤X).trans allowed)
  let E := insert Filter.widthZ.val (locals 67) ∪ ({139}:Finset ℕ)
  have ve : SameOutside E v e := (va.mono Finset.subset_union_left).update (Finset.mem_union_right _ (by decide) : 139∈E) 1
  have early : SameOutside {139} a e := (SameOutside.refl _ _).update (by decide : 139∈({139}:Finset ℕ)) _
  have packed := h.current.keep ve (by
    intro i hit; have lo := (Finset.mem_Ico.mp hit).1
    exact fun hw => by have := (Finset.mem_Ico.mp ((by decide : E⊆Face.bankArea) hw)).2; omega)
  obtain ⟨f,j,loop,_,ef,keepF,bill⟩ := filterMembersIn B z q vs ops pk before hi zH zs (by omega) endAt hm hd hs lenT aw
    (by omega) w ⟨cap,allowed⟩ e ⟨h.mat.keepBank ve (by decide) (by decide),local_literals (ve.mono (by decide : E⊆locals 141)) h.lit,
    (ve _ (by decide)).trans h.accepted,(ve _ (by decide)).trans h.count,(ve _ (by decide)).trans h.cand,(ve _ (by decide)).trans h.diff,
    h.coeff.keep (by decide : 256≤257) (ve.mono (by decide)),packed,(ve _ (by decide)).trans h.width,(early _ (by decide)).trans width,
    keepPair ve (by decide) (by decide) h.ref,by simp [e,Filter.keep],h.cash.keep ve (by decide) (by decide)⟩
  let Rg := E ∪ Filter.membersRegs
  have vf : SameOutside (Rg∪words dp d) v f := (ve.mono ((by decide : E⊆Rg).trans Finset.subset_union_left)).trans
    (ef.mono (Finset.union_subset_union (by decide : Filter.membersRegs⊆Rg) (by rfl)))
  have regs (r : R) (free : r.val∉Rg) := vf r.val (Finset.notMem_union.mpr ⟨free,fun h => by have := r.isLt; have := (Finset.mem_Ico.mp h).1; omega⟩)
  have safe (i : ℕ) (high : 257 < i) (out : i<dp ∨ dp+d≤ i) : i∉Rg∪words dp d := Finset.notMem_union.mpr
    ⟨fun hw => by have := (Finset.mem_Ico.mp ((by decide : Rg⊆Face.bankArea) hw)).2; omega,
      fun hw => by have := Finset.mem_Ico.mp hw; omega⟩
  have rest := h.current.keep vf (by intro i hit; have lo := (Finset.mem_Ico.mp hit).1; exact safe i (by omega) (Or.inr (by omega)))
  have raw := h.coeff.untouched vf (by intro i; exact safe _ (by omega) (Or.inl (by have := i.isLt; omega)))
  obtain ⟨out,l,save,_,_⟩ := filterSaveIn z vs t.out (by omega : 257<bp-d) (by omega) (by omega : zp+d≤bp-d)
    (by omega : bp≤T) aw (by omega) (by omega) w ⟨cap,allowed⟩ f ⟨keepF,(regs Filter.accepted (by decide)).trans h.accepted,
      (regs Filter.number (by decide)).trans h.count,(regs Filter.vec (by decide)).trans h.cand,(regs rank (by decide)).trans h.mat.columns,
      ⟨(regs 44 (by decide)).trans h.lit.1,(regs 45 (by decide)).trans h.lit.2.1,(regs 46 (by decide)).trans h.lit.2.2⟩,rest,raw⟩
  exact ⟨_,_,measure.seq (on.seq (loop.seq (save.seq (Steps.skip _ _))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
