import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMemberDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMembers
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 11000

theorem members_debit {m d p s bp zp dp : ℕ} (B : Mat m d) (z : Coeff d) (q : ℚ) (vs : List (Coeff d)) (v : Memory)
    (mat : BasisAt B p s v) (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ct : v number.val=(vs.length : ℤ)) (cand : v vec.val=(zp : ℤ)) (diffP : v diff.val=(dp : ℤ))
    (zHigh : 257<zp) (data : CoeffAt v zp z) (old : Packed v bp vs) (zBefore : zp+d≤dp) (above : dp+d≤bp)
    (wbV : v wb.val=(width B : ℤ)) (widthV : v widthZ.val=(zwidth z : ℤ)) (ref : Rational.Pair v key.val q)
    (flag : v keep.val=1) (ops pk : ℕ) (cash : Ledger v ops pk) :
    Executed.count (times 211 212 number testMember) v ≤ (vs.foldlM (compareMember B (q,z)) true).work+5 := by
  let D := membersRegs∪words dp d
  let W := memberRegs∪words dp d
  let S := memberPrefix B (q,z) vs ops pk
  let F (j : ℕ) := (S j).localOps
  have next (j : Fin vs.length) : F (j.val+1)=F j.val+arithmeticFee (width B+zwidth z+zwidth vs[j]) := by
    dsimp only [F,S]; rw [memberPrefix_next]; rfl
  have allow (j : Fin vs.length) : F j.val+(5+0)≤F (j.val+1) := by
    rw [next j]; have enough : 64≤arithmeticFee (width B+zwidth z+zwidth vs[j]) := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 8)
    omega
  let I (j : ℕ) (a : Memory) := SameOutside D v a ∧ a keep.val=Layer.boolWord (S j).out ∧ Ledger a (S j).localOps (S j).peak
  have ctr : cursors 211 212⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (i : ℕ) {a b : Memory} (fr : SameOutside (cursors 211 212) a b) (state : I i a) : I i b :=
    ⟨state.1.trans (fr.mono ctr),(fr _ (by decide)).trans state.2.1,state.2.2.keep fr (by decide) (by decide)⟩
  have step (i : Fin vs.length) (a : Memory) (h : I i.val a) (ix : a 211=(i.val : ℤ)) (_ : a 212=((vs.length-i.val : ℕ) : ℤ))
      (_ : a 45=1) : ∃ b, Physical testMember a b ∧ SameOutside W a b ∧ I (i.val+1) b ∧ F i.val+(5+0)+Executed.count testMember a≤F (i.val+1) := by
    have regs (r : R) (ok : r.val∉membersRegs) := h.1 r.val (Finset.notMem_union.mpr ⟨ok,fun x => by have := r.isLt; have := (Finset.mem_Ico.mp x).1; omega⟩)
    have small : membersRegs⊆Face.bankArea := by decide
    have immutable {addr : ℕ} (high : 257<addr) (out : addr<dp ∨ dp+d≤addr) : addr∉D :=
      Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp (small x)).2; omega,
        fun x => by have := Finset.mem_Ico.mp x; omega⟩
    have ca := data.untouched h.1 (by intro j; exact immutable (by omega) (Or.inl (by have := j.isLt; omega)))
    have ma := Height.keep_basis_below mat before hi h.1 small (by decide) (fun _ x => (Finset.mem_Ico.mp x).1)
    have xv := (old i).untouched h.1 (by intro j; exact immutable (by omega) (Or.inr (by omega)))
    have la : Literals a := ⟨(regs 44 (by decide)).trans lit.1,(regs 45 (by decide)).trans lit.2.1,(regs 46 (by decide)).trans lit.2.2⟩
    obtain ⟨b,one,ab,ok,bill⟩ := member_path B z vs[i] q a ma before hi la ((regs accepted (by decide)).trans acceptedP) ix
      ((regs vec (by decide)).trans cand) ((regs diff (by decide)).trans diffP) ca xv zBefore (by omega) ((regs wb (by decide)).trans wbV)
      ((regs widthZ (by decide)).trans widthV) ⟨(regs key (by decide)).trans ref.num,(regs 145 (by decide)).trans ref.den⟩
      _ h.2.1 _ _ h.2.2
    have price := member_debit B z vs[i] a ma before hi la ((regs accepted (by decide)).trans acceptedP) ix
      ((regs vec (by decide)).trans cand) ((regs diff (by decide)).trans diffP) ca xv zBefore (by omega)
    exact ⟨_,one,ab,⟨h.1.trans (ab.mono (Finset.union_subset_union Finset.subset_union_right (by rfl))),
      by simpa only [S,memberPrefix_next,Bind.bind] using ok,by simpa only [S,memberPrefix_next,Bind.bind] using bill⟩,
      by rw [next i]; omega⟩
  have init : I 0 v := ⟨SameOutside.refl _ _,flag,cash⟩
  have free (r : R) (ok : r.val∉memberRegs) : r.val∉W := Finset.notMem_union.mpr ⟨ok,fun x => by have := (Finset.mem_Ico.mp x).1; have := r.isLt; omega⟩
  have pay := Executed.times_charged F 0 allow (by decide) (by decide) (by decide) (by decide)
    (free 211 (by decide)) (free 212 (by decide)) (free 45 (by decide)) stable step v init ct lit.1 lit.2.1
  let res := vs.foldlM (compareMember B (q,z)) true
  have full : S vs.length=⟨res.out,ops+res.localOps,res.calls,max pk res.peak⟩ := by
    dsimp only [S,memberPrefix]; rw [List.take_length,Face.fold_run]; rfl
  have zeroF : F 0=ops := rfl
  have endF : F vs.length=ops+res.localOps := by simp only [F,full]
  rw [zeroF,endF,Nat.zero_mul,Nat.add_zero] at pay
  have bound : res.localOps≤res.work := Nat.le_add_right ..
  change _≤res.work+5; omega

theorem save_count {d bp zp : ℕ} (m : Memory) (z : Coeff d) (yes : Bool)
    (on : m keep.val=Layer.boolWord yes) (ptr : m accepted.val=(bp : ℤ)) (cand : m vec.val=(zp : ℤ))
    (hi : 257<bp-d) (room : d≤bp) (apart : zp+d≤bp-d) (dim : m rank.val=(d : ℤ)) (lit : Literals m) (raw : CoeffAt m zp z) :
    Executed.count (.ifPos keep save .skip) m ≤ 8+11*d := by
  cases yes
  · have off : ¬0 < m keep.val := by rw [on]; decide
    rw [Executed.no off (Physical.skip m),Executed.skip]; omega
  · have go : 0 < m keep.val := by rw [on]; exact zero_lt_one
    let e := m.update 209 (m 209-m 161)
    have set : Physical (op (.sub accepted accepted rank)) m e := Physical.instruction _ _ (by simp [Named.Op.lower])
    have me : SameOutside {209} m e := (SameOutside.refl _ _).update (by decide : 209∈({209} : Finset ℕ)) _
    have base : e accepted.val=((bp-d : ℕ) : ℤ) := by
      have pp : m 209=(bp : ℤ) := ptr
      have dd : m 161=(d : ℤ) := dim
      simp [e,accepted,Finsupp.update_apply,pp,dd,Int.ofNat_sub room]
    have l := local_literals (me.mono (by decide : ({209} : Finset ℕ)⊆locals 210)) lit
    have r := (me rank.val (by decide)).trans dim
    have src := (me vec.val (by decide)).trans cand
    obtain ⟨b,copy,_,_⟩ := copyZ_path accepted vec (bp-d) zp z e hi (by decide) (by decide)
      base src r l (raw.bank me (by decide)) (ReadableDuring.left apart)
    have c := copyZ_count accepted vec (bp-d) zp e hi (raw.imp And.left And.left) (by decide) (by decide) base src r l
    have tick : Physical (op (inc number)) b ((inc number).lower bank 0 |>.eval b false) := Physical.instruction _ _ (by simp [inc,Named.Op.lower])
    let tail := tick.seq (Physical.skip _)
    have full : Physical save m _ := set.seq (copy.seq tail)
    rw [Executed.yes go full]
    change 1+Executed.count (.seq (op (.sub accepted accepted rank)) (.seq (copyZ accepted vec) (.seq (op (inc number)) .skip))) m≤_
    rw [Executed.seq set (copy.seq tail),Executed.seq copy tail,Executed.seq tick (Physical.skip _),Executed.skip,
      Executed.atom _ m (by simp [Named.Op.lower]),Executed.atom _ b (by simp [inc,Named.Op.lower])]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
