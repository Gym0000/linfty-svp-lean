import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMember

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def membersRegs := cursors 211 212∪memberRegs
def memberPrefix {m d} (B : Mat m d) (k : Scored d) (xs : List (Coeff d)) (ops pk j : ℕ) :=
  (xs.take j).foldl (fun r x => r >>= fun yes => compareMember B k yes x) (⟨true,ops,[],pk⟩ : Run Bool)
theorem memberPrefix_next {m d} (B : Mat m d) (k : Scored d) (xs : List (Coeff d)) (ops pk : ℕ) (j : Fin xs.length) :
    memberPrefix B k xs ops pk (j.val+1)=(memberPrefix B k xs ops pk j.val >>= fun y => compareMember B k y xs[j]) := by
  unfold memberPrefix; rw [List.take_succ_eq_append_getElem j.isLt,List.foldl_append]; rfl

theorem members_path {m d p s bp zp dp : ℕ} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (v : Memory)
    (mat : BasisAt B p s v) (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ct : v number.val=(vs.length : ℤ)) (cand : v vec.val=(zp : ℤ)) (diffP : v diff.val=(dp : ℤ))
    (zHigh : 257<zp) (data : CoeffAt v zp z) (old : Packed v bp vs) (zBefore : zp+d≤dp) (above : dp+d≤bp)
    (wbV : v wb.val=(width B : ℤ)) (widthV : v widthZ.val=(zwidth z : ℤ)) (ref : Rational.Pair v key.val q)
    (flag : v keep.val=1) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let res := vs.foldlM (compareMember B (q,z)) true
    ∃ u, Physical (times 211 212 number testMember) v u ∧ SameOutside (membersRegs∪words dp d) v u ∧
      u keep.val=Layer.boolWord res.out ∧ Ledger u (ops+res.localOps) (max pk res.peak) := by
  intro res
  let D := membersRegs∪words dp d
  let W := memberRegs∪words dp d
  let S := memberPrefix B (q,z) vs ops pk
  let I (j : ℕ) (a : Memory) := a keep.val=Layer.boolWord (S j).out ∧ Ledger a (S j).localOps (S j).peak
  have ctr : cursors 211 212⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have free (r : R) (ok : r.val∉memberRegs) : r.val∉W := Finset.notMem_union.mpr ⟨ok,fun x => by have := (Finset.mem_Ico.mp x).1; have := r.isLt; omega⟩
  obtain ⟨u,run,frame,flagU,paid⟩ := framedTimes 211 212 number testMember vs.length D W I
    (SameOutside.refl _ v) ⟨flag,cash⟩ ct lit.1 lit.2.1
    (free := ⟨free 211 (by decide),free 212 (by decide),free 45 (by decide)⟩)
    (controls := ctr) (writes := Finset.union_subset_union Finset.subset_union_right (by rfl))
    (fun _ _ _ f s => ⟨(f _ (by decide)).trans s.1,s.2.keep f (by decide) (by decide)⟩)
    (fun i a prior state ix => by
      have regs (r : R) (ok : r.val∉membersRegs) := prior r.val (Finset.notMem_union.mpr ⟨ok,fun x => by have := r.isLt; have := (Finset.mem_Ico.mp x).1; omega⟩)
      have small : membersRegs⊆Face.bankArea := by decide
      have immutable {addr : ℕ} (high : 257<addr) (out : addr<dp ∨ dp+d≤addr) : addr∉D :=
        Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp (small x)).2; omega,
          fun x => by have := Finset.mem_Ico.mp x; omega⟩
      have ca := data.untouched prior (by intro j; exact immutable (by omega) (Or.inl (by have := j.isLt; omega)))
      have ma := Height.keep_basis_below mat before hi prior small (by decide) (fun _ x => (Finset.mem_Ico.mp x).1)
      have xv := (old i).untouched prior (by intro j; exact immutable (by omega) (Or.inr (by omega)))
      have la : Literals a := ⟨(regs 44 (by decide)).trans lit.1,(regs 45 (by decide)).trans lit.2.1,(regs 46 (by decide)).trans lit.2.2⟩
      obtain ⟨b,one,ab,ok,bill⟩ := member_path B z vs[i] q a ma before hi la ((regs accepted (by decide)).trans acceptedP) ix
        ((regs vec (by decide)).trans cand) ((regs diff (by decide)).trans diffP) ca xv zBefore (by omega) ((regs wb (by decide)).trans wbV)
        ((regs widthZ (by decide)).trans widthV) ⟨(regs key (by decide)).trans ref.num,(regs 145 (by decide)).trans ref.den⟩
        _ state.1 _ _ state.2
      exact ⟨_,one,ab,
        by simpa only [S,memberPrefix_next,Bind.bind] using ok,by simpa only [S,memberPrefix_next,Bind.bind] using bill⟩)
  have full : S vs.length=⟨res.out,ops+res.localOps,res.calls,max pk res.peak⟩ := by dsimp only [S,memberPrefix]; rw [List.take_length,Face.fold_run]; rfl
  exact ⟨_,run,frame,by simpa only [full] using flagU,by simpa only [full] using paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
