import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterMember
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMembers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Filter (memberPrefix membersRegs memberRegs memberPrefix_next compareMember)
set_option maxRecDepth 12000

noncomputable def membersFee {m d} (B : Mat m d) (z : Coeff d) (vs : List (Coeff d)) :=
  Finset.univ.sup (fun i : Fin vs.length => arithmeticFee (width B+zwidth z+zwidth vs[i])/4-13)

noncomputable def membersWords {m d} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (ops pk : ℕ) :=
  max (max 1 vs.length.size) (Finset.univ.sup (fun i : Fin vs.length =>
    let t := memberPrefix B (q,z) vs ops pk i.val
    memberWords B z vs[i] q t.localOps t.peak))

structure MembersIn {m d} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (p s bp zp dp ops pk : ℕ) (v : Memory) : Prop where
  mat : BasisAt B p s v
  lit : Literals v
  accepted : v Filter.accepted.val=(bp:ℤ)
  count : v Filter.number.val=(vs.length:ℤ)
  cand : v Filter.vec.val=(zp:ℤ)
  diff : v Filter.diff.val=(dp:ℤ)
  coeff : CoeffAt v zp z
  current : Packed v bp vs
  width : v wb.val=(C5.width B:ℤ)
  widthZ : v Filter.widthZ.val=(zwidth z:ℤ)
  ref : Rational.Pair v Filter.key.val q
  flag : v Filter.keep.val=1
  cash : Ledger v ops pk

theorem filterMembersIn {m d p s bp zp dp T X : ℕ} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (ops pk : ℕ)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (zH : 257<zp) (zBefore : zp+d≤dp) (above : dp+d≤bp)
    (endAt : bp+vs.length*d≤T) (hm : m≤T) (hd : d≤T) (hs : s≤T) (lenT : vs.length≤T)
    (aw : T.size≤X) (wide : membersWords B z q vs ops pk≤X) :
    let result := vs.foldlM (compareMember B (q,z)) true
    FragmentIn (MV.times 211 212 Filter.number Filter.testMember) (membersRegs∪words dp d) (MembersIn B z q vs p s bp zp dp ops pk)
      (fun u => u Filter.keep.val=Layer.boolWord result.out ∧ Ledger u (ops+result.localOps) (max pk result.peak))
      ⟨SlideMeasure.cost vs.length (membersFee B z vs),T,X⟩ := by
  intro result w fit v initial
  let D := membersRegs∪words dp d
  let W := memberRegs∪words dp d
  let S := memberPrefix B (q,z) vs ops pk
  let I (j : ℕ) (a : Memory) := SameOutside D v a ∧ a Filter.keep.val=Layer.boolWord (S j).out ∧ Ledger a (S j).localOps (S j).peak
  have ctr : cursors 211 212⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (i : ℕ) {a b : Memory} (fr : SameOutside (cursors 211 212) a b) (state : I i a) : I i b :=
    ⟨state.1.trans (fr.mono ctr),(fr _ (by decide)).trans state.2.1,state.2.2.keep fr (by decide) (by decide)⟩
  have free (r : R) (ok : r.val∉memberRegs) : r.val∉W := Finset.notMem_union.mpr ⟨ok,fun h => by have := r.isLt; have := (Finset.mem_Ico.mp h).1; omega⟩
  have loop := FragmentIn.times 211 212 Filter.number Filter.testMember vs.length (membersFee B z vs) T X I W (by decide) (by decide)
    (by decide) (by decide) (free 211 (by decide)) (free 212 (by decide)) (free 45 (by decide)) stable
    (by omega) ((le_max_left ..).trans wide) (by
      intro i win wf a pre
      obtain ⟨h,ix,_,_⟩ := pre
      have regs (r : R) (ok : r.val∉membersRegs) := h.1 r.val (Finset.notMem_union.mpr ⟨ok,fun x => by have := r.isLt; have := (Finset.mem_Ico.mp x).1; omega⟩)
      have small : membersRegs⊆Face.bankArea := by decide
      have immutable {addr : ℕ} (high : 257<addr) (out : addr<dp ∨ dp+d≤addr) : addr∉D :=
        Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp (small x)).2; omega,fun x => by have := Finset.mem_Ico.mp x; omega⟩
      have ca := initial.coeff.untouched h.1 (by intro j; exact immutable (by omega) (Or.inl (by have := j.isLt; omega)))
      have ma := Height.keep_basis_below initial.mat before hi h.1 small (by decide) (fun _ x => (Finset.mem_Ico.mp x).1)
      have xv := (initial.current i).untouched h.1 (by intro j; exact immutable (by omega) (Or.inr (by omega)))
      have la : Literals a := ⟨(regs 44 (by decide)).trans initial.lit.1,(regs 45 (by decide)).trans initial.lit.2.1,(regs 46 (by decide)).trans initial.lit.2.2⟩
      have cost : memberWords B z vs[i] q (S i.val).localOps (S i.val).peak≤X :=
        (Finset.le_sup (s := Finset.univ) (f := fun j : Fin vs.length => memberWords B z vs[j] q (S j.val).localOps (S j.val).peak)
          (Finset.mem_univ i)).trans ((le_max_right ..).trans wide)
      have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at bound
      obtain ⟨b,k,path,fee,ab,ok,bill⟩ := filterMemberIn B z vs[i] q (S i.val).out _ _ before hi zBefore (by omega) (by omega)
        hm hd hs (i.isLt.le.trans lenT) aw cost win wf a ⟨ma,la,(regs Filter.accepted (by decide)).trans initial.accepted,ix,
          (regs Filter.vec (by decide)).trans initial.cand,(regs Filter.diff (by decide)).trans initial.diff,ca,xv,(regs wb (by decide)).trans initial.width,
          (regs Filter.widthZ (by decide)).trans initial.widthZ,⟨(regs Filter.key (by decide)).trans initial.ref.num,(regs 145 (by decide)).trans initial.ref.den⟩,
          h.2.1,h.2.2⟩
      refine ⟨_,_,path,fee.trans (Finset.le_sup (s := Finset.univ) (f := fun i : Fin vs.length =>
        arithmeticFee (C5.width B+zwidth z+zwidth vs[i])/4-13) (Finset.mem_univ i)),ab,
        h.1.trans (ab.mono (Finset.union_subset_union Finset.subset_union_right (by rfl))),
        by simpa only [S,memberPrefix_next,Bind.bind] using ok,by simpa only [S,memberPrefix_next,Bind.bind] using bill⟩)
  have init : I 0 v := ⟨SameOutside.refl _ _,initial.flag,initial.cash⟩
  obtain ⟨u,k,path,fee,_,out⟩ := loop w fit v ⟨init,initial.count,initial.lit.1,initial.lit.2.1⟩
  have full : S vs.length=⟨result.out,ops+result.localOps,result.calls,max pk result.peak⟩ := by
    dsimp only [S,memberPrefix]; rw [List.take_length,Face.fold_run]; rfl
  exact ⟨u,k,path,fee,out.1,by simpa only [full] using out.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
