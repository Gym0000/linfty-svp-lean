import LinftySVP.Layered.Impl.ReduceBasis.MVEnumNeighbors

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def settleOps : Ops := [.sub addr Pop.winner one,.store addr one,mov Relax.u current] ++ qmov Relax.lo Pop.score
def settleParts := [copyZ current Pop.winner,block settleOps]
def settleRegs : Finset ℕ := vecTemps ∪ {181,182,183}
def settleWrites (d zp k : ℕ) := settleRegs ∪ (words zp d ∪ {k})

theorem locate {base d n a j q z} (location : Pop.Located base d n a) (result : @Pop.Selected d a (some (j,q,z))) :
    ∃ i : Fin n, i.val=j ∧ a Pop.winner.val=((Slots.atIndex base d i.val+1 : ℕ) : ℤ) ∧
      CoeffAt a (Slots.atIndex base d i.val+1) z := by
  obtain ⟨ix,_,p,hi,wp,coeff⟩ := result
  rcases location with no|⟨i,idx,ptr⟩
  · rw [no] at wp; omega
  · have eq : p=Slots.atIndex base d i.val+1 := by exact_mod_cast wp.symm.trans ptr
    exact ⟨i,by exact_mod_cast idx.symm.trans ix,ptr,eq ▸ coeff⟩

theorem settle_path {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (old : Slots.At A tb a) (j : Fin A.size) (q : ℚ) (z : Coeff d)
    (selected : Pop.Selected a (some (j.val,q,z))) (located : Pop.Located tb d n a) :
    let k := Slots.atIndex tb d j.val
    ∃ e, Physical (seqs settleParts) a e ∧ SameOutside (settleWrites d zp k) a e ∧
      Slots.At (A.setIfInBounds j.val (some (z,false))) tb e ∧ CoeffAt e zp z ∧
      e Relax.u.val=(zp : ℤ) ∧ Rational.Pair e 182 q := by
  intro k
  obtain ⟨i,eq,ptr,rep⟩ := locate located selected
  have pk : a Pop.winner.val=((k+1 : ℕ) : ℤ) := by simpa [eq,k] using ptr
  have src : CoeffAt a (k+1) z := by simpa [eq,k] using rep
  have hi := h.layout.above
  have dp' := h.layout.residual
  have order := h.ordered
  have start : tb≤k := Nat.le_add_right ..
  have kHi : 257<k := by omega
  obtain ⟨b,copy,ab,currentB⟩ := copyZ_path current Pop.winner zp (k+1) z a hi (by decide) (by decide)
    h.currentPtr pk h.input.matrix.columns h.input.literals src (ReadableDuring.right (by omega))
  have reg (r : R) (lo : 120≤r.val) := outside_cursor hi ab r lo
  have wp : b 146=((k+1 : ℕ) : ℤ) := (reg Pop.winner (by decide)).trans pk
  have qq : Rational.Pair b 144 q :=
    ⟨(reg 144 (by decide)).trans selected.2.1.num,(reg 145 (by decide)).trans selected.2.1.den⟩
  have num := qq.num
  have den : b 145=(q.den : ℤ) := qq.den
  have cur : b 169=(zp : ℤ) := (reg current (by decide)).trans h.currentPtr
  have lit := vector_literals hi ab h.input.literals
  let e := evalBlock settleOps b
  have write := Physical.blockRun settleOps b (by simp [settleOps,qmov,mov,Named.Op.lower])
  let L : Finset ℕ := {48,181,182,183}
  have fetch : (((k+1 : ℕ) : ℤ)-1).toNat=k := by omega
  have be : SameOutside (L∪{k}) b e := evalBlock_frame (by
    simp [settleOps,L,qmov,mov,Pop.winner,Relax.u,Relax.lo,addr,one,writesIn,Named.Op.lower,bank,
      Op.eval,Op.writeAddress,Finsupp.update_apply,wp,lit.2.1,fetch])
  have head : e k=1 := by
    simp (disch := omega) [e,settleOps,Relax.u,current,Relax.lo,Pop.score,Pop.winner,qmov,mov,zero,one,addr,
      evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wp,lit.2.1,fetch,ite_eq_right]
  have tab := old.untouched ab (by
    intro l mem
    have base : tb≤l := (Finset.mem_Ico.mp mem).1
    have high : 257<l := by omega
    simp [vecTemps,outside_data (n := 120) (by decide) high,words]; omega)
  have orig := src.untouched ab (by
    intro i; have low : 257<k+1+i.val := by omega
    simp [vecTemps,outside_data (n := 120) (by decide) low,words]; omega)
  have finalZ := orig.untouched be (by intro i; simp [L]; omega)
  have payload : ∀ i : Fin d, e (k+1+i.val)=z i := finalZ.elim (fun bad => by omega) And.right
  have frame : SameOutside (settleWrites d zp k) a e := by
    apply (ab.mono (Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left)).trans
    exact be.mono (Finset.union_subset_union (by decide : L⊆settleRegs) Finset.subset_union_right)
  have sub : L∪{k}⊆Face.bankArea∪words k (d+1) :=
    Finset.union_subset_union (by decide : L⊆Face.bankArea) (Finset.singleton_subset_iff.mpr (by simp [words]))
  refine ⟨e,copy.seq (write.seq (Physical.skip _)),frame,tab.assign j z false (be.mono sub) head payload,
    currentB.untouched be (by intro i; have := i.isLt; simp [L]; omega),?_,?_⟩
  all_goals try constructor
  all_goals simp (disch := omega) [e,settleOps,Relax.u,current,Relax.lo,Pop.score,Pop.winner,qmov,mov,zero,one,addr,
    evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wp,lit.2.1,lit.1,fetch,num,den,cur,ite_eq_right]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
