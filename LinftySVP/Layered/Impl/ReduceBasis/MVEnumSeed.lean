import LinftySVP.Layered.Impl.ReduceBasis.MVEnumInit
import LinftySVP.Layered.Impl.ReduceBasis.MVParityPath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def seedRegs : Finset ℕ := vecTemps ∪ {190,191,192}

theorem seed_stages {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (z : Coeff d) (vec : CoeffAt a zp z) :
    let j := C5.parity z
    let k := Slots.atIndex tb d j
    ∃ b c e u, Physical (keyOf current 191) a b ∧ Physical (Slots.entry 192 191) b c ∧
      Physical (block [.store 192 two,.add 190 192 one]) c e ∧ Physical (copyZ 190 current) e u ∧
      e 190=((k+1 : ℕ) : ℤ) ∧ e current.val=(zp : ℤ) ∧ e rank.val=(d : ℤ) ∧ Literals e ∧
      SameOutside (seedRegs ∪ words k (d+1)) a u ∧ u k=2 ∧ (∀ i : Fin d, u (k+1+i.val)=z i) := by
  intro j k
  have hi := h.layout.above
  have sep := h.layout.residual
  have cap := h.ordered
  have low : tb≤k := Nat.le_add_right ..
  have kh : 257<k := by omega
  have values : ∀ i : Fin d, a (zp+i.val)=z i := vec.elim (fun q => by omega) And.right
  obtain ⟨b,parity,ab,ib⟩ := key_path z current 191 zp a hi h.currentPtr h.input.matrix.columns h.input.literals values
  obtain ⟨c,loc,bc,pc⟩ := Slots.entry_path tb d j b 192 191 (by decide) ((ab _ (by decide)).trans h.tablePtr)
    ((ab _ (by decide)).trans h.input.matrix.columns) ib ((ab _ (by decide)).trans h.input.literals.2.1)
  let os : Ops := [.store 192 two,.add 190 192 one]
  let e := evalBlock os c
  have set := Physical.blockRun os c (by simp [os,Named.Op.lower])
  have ac : SameOutside seedRegs a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have ptr : c 192=(k : ℤ) := pc
  have lit := local_literals (ac.mono (show seedRegs⊆locals 193 by decide)) h.input.literals
  have ce := evalBlock_frame (d := ({190,k} : Finset ℕ)) (ops := os) (m := c) (by
    simp [os,writesIn,Op.writeAddress,Named.Op.lower,bank,ptr])
  have head : e k=2 := by simp [e,os,two,Named.Op.lower,bank,Op.eval,evalBlock,Finsupp.update_apply,ptr,lit.2.2,show k≠190 by omega]
  have dest : e 190=((k+1 : ℕ) : ℤ) := by
    simp [e,os,one,Named.Op.lower,bank,Op.eval,evalBlock,Finsupp.update_apply,ptr,lit.2.1,
      show 192≠k by omega,show 45≠k by omega]
  have fr : SameOutside (insert k seedRegs) a e := (ac.mono (Finset.subset_insert ..)).trans (ce.mono (by
    intro i atI; simp only [Finset.mem_insert,Finset.mem_singleton] at atI ⊢; rcases atI with rfl|rfl
    · exact Or.inr (by decide)
    · exact Or.inl rfl))
  have reg (r : R) (safe : r.val∉seedRegs) : e r.val=a r.val := fr _ (by have := r.isLt; simp [safe]; omega)
  have zE := vec.untouched fr (by
    intro i
    have bank : zp+i.val∉seedRegs := fun atI => by
      have g := (show seedRegs⊆Face.bankArea by decide) atI; simp [Face.bankArea] at g; omega
    simp [bank]; have := i.isLt; omega)
  have const : Literals e := ⟨(reg 44 (by decide)).trans h.input.literals.1,(reg 45 (by decide)).trans h.input.literals.2.1,
    (reg 46 (by decide)).trans h.input.literals.2.2⟩
  have srcE := (reg current (by decide)).trans h.currentPtr
  have rankE := (reg rank (by decide)).trans h.input.matrix.columns
  obtain ⟨u,copy,eu,zz⟩ := copyZ_path 190 current (k+1) zp z e (by omega) (by decide) (by decide)
    dest srcE rankE const zE
    (ReadableDuring.left (by omega))
  have kept := (eu k (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans head
  let D := seedRegs ∪ words k (d+1)
  have au : SameOutside D a u := by
    apply (fr.mono ?_).trans (eu.mono ?_)
    · intro i h; rcases Finset.mem_insert.mp h with rfl|reg
      · exact Finset.mem_union_right _ (by simp [words])
      · exact Finset.mem_union_left _ reg
    · intro i h; rcases Finset.mem_union.mp h with reg|arr
      · exact Finset.mem_union_left _ ((show vecTemps⊆seedRegs by decide) reg)
      · apply Finset.mem_union_right; simp [words] at arr ⊢; omega
  exact ⟨b,c,e,u,parity,loc,set,copy,dest,srcE,rankE,const,au,kept,zz.elim (fun e => by omega) And.right⟩

theorem seed_path {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (z : Coeff d) (vec : CoeffAt a zp z) (A : Table d) (tab : Slots.At A tb a) (inside : C5.parity z<A.size) :
    let j := C5.parity z
    let k := Slots.atIndex tb d j
    ∃ u, Physical seedCurrent a u ∧ SameOutside (seedRegs ∪ words k (d+1)) a u ∧
      Slots.At (A.setIfInBounds j (some (z,true))) tb u := by
  intro j k
  obtain ⟨_,_,_,u,parity,loc,set,copy,_,_,_,_,frame,tag,values⟩ := seed_stages h z vec
  exact ⟨u,parity.seq (loc.seq (set.seq (copy.seq (Physical.skip _)))),frame,
    tab.assign ⟨j,inside⟩ z true (frame.mono (Finset.union_subset_union (by decide : seedRegs⊆Face.bankArea) (by rfl))) tag values⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
