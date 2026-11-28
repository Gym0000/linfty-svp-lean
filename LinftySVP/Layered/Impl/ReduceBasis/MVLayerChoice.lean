import LinftySVP.Layered.Impl.ReduceBasis.MVLayerSnoc
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerDoneItem
import LinftySVP.Layered.Impl.ReduceBasis.MVMatrixCopy
import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxInspect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def insertRegs : Finset ℕ := Relax.registers
def scratchWrites (dp d : ℕ) := insertRegs ∪ words dp d

structure TableInput {m d} (B : Mat m d) (A : Table d) (p s tb dp : ℕ) (v : Memory) : Prop where
  matrix : BasisAt B p s v
  basisBelow : ∀ (i : Fin m) (j : Fin d), p+i.val*s+2*j.val+1 < dp
  tableBelow : tb+A.size*(d+1) ≤ dp
  stored : Slots.At A tb v
  tablePtr : v table.val=(tb : ℤ)
  count : v slots.val=(A.size : ℤ)
  dest : v joined.val=(dp : ℤ)
  width : v wb.val=(C5.width B : ℤ)
  literals : Literals v

theorem TableInput.keep {m d B A p s tb dp a b} (h : @TableInput m d B A p s tb dp a) (f : SameOutside (scratchWrites dp d) a b) :
    TableInput B A p s tb dp b := by
  have above := h.stored.above
  have sep := h.tableBelow
  have high : 257 < dp := by omega
  have rg (r : R) (free : r.val∉insertRegs) := f r.val (by have := r.isLt; simp [scratchWrites,words,free]; omega)
  have mat := Height.keep_basis_below h.matrix h.basisBelow high f (by decide) (by decide) (fun _ hx => (Finset.mem_Ico.mp hx).1)
  have tab := h.stored.untouched f (by
    intro i hi; have range := Finset.mem_Ico.mp hi
    have no : i∉insertRegs := fun x => by have := (show insertRegs⊆Face.bankArea by decide) x; simp [Face.bankArea] at this; omega
    simp [scratchWrites,words,no]; omega)
  exact ⟨mat,h.basisBelow,h.tableBelow,tab,(rg table (by decide)).trans h.tablePtr,(rg slots (by decide)).trans h.count,
    (rg joined (by decide)).trans h.dest,(rg wb (by decide)).trans h.width,(rg 44 (by decide)).trans h.literals.1,
    (rg 45 (by decide)).trans h.literals.2.1,(rg 46 (by decide)).trans h.literals.2.2⟩

def oldParts : List Text := [op (.add Relax.old Relax.slot one),coeffWidth Relax.old Relax.oldWidth,scoreCode zero joined,
  block (qmov Relax.q metric),scoreCode zero Relax.old,Relax.compareOld]

theorem old_path {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z w : Coeff d) (k : ℕ)
    (high : 257 < k) (ptr : a Relax.slot.val=(k : ℤ)) (vecZ : CoeffAt a dp z) (vecW : CoeffAt a (k+1) w) (enabled : a 194=1) :
    ∃ b, Physical (seqs oldParts) a b ∧ SameOutside (Relax.occupiedWrites ∪ {188,189}) a b ∧
      b 193=(zwidth w : ℤ) ∧ b 194=if C5.score B 0 z < C5.score B 0 w then 1 else 0 := by
  let move := Named.Op.add Relax.old Relax.slot one
  let b := (move.lower bank 0).eval a false
  obtain ⟨first, ab⟩ := Physical.atomFrame move a 190
  have bp : b 190=((k+1 : ℕ) : ℤ) := by
    change a 192=(k : ℤ) at ptr
    simp [b,move,Relax.old,Relax.slot,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,h.literals.2.1]
  have all {E : Finset ℕ} (incl : E⊆insertRegs) : E⊆scratchWrites dp d := incl.trans Finset.subset_union_left
  have hb := h.keep (ab.mono (all (by decide)))
  obtain ⟨c,width,bc,prior⟩ := coeffWidth_path Relax.old Relax.oldWidth (k+1) w b (by decide) (by decide) (by decide) (by decide)
    hb.literals hb.matrix.columns bp (vecW.bank ab (by decide))
  let E : Finset ℕ := {190,193} ∪ locals 110
  have ac : SameOutside E a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono (all (by decide)))
  obtain ⟨e,sc,ce,zq⟩ := origin_score_path B z joined hc.matrix (vecZ.bank ac (by decide)) hc.dest hc.literals (by decide)
  let os := qmov Relax.q metric
  let g := evalBlock os e
  obtain ⟨copy, eg⟩ := Physical.blockFrame os e {188,189}
  let G := E∪({188,189} : Finset ℕ)
  have ag : SameOutside G a g := ((ac.trans (ce.mono (by decide))).mono Finset.subset_union_left).trans (eg.mono Finset.subset_union_right)
  have hg := h.keep (ag.mono (all (by decide)))
  have le := local_literals ce hc.literals
  have val : Rational.Pair g 188 (C5.score B 0 z) := by constructor <;> simp [g,os,Relax.q,metric,qmov,mov,zero,
    evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zq.num,zq.den,le.1]
  have addr := (eg 190 (by decide)).trans ((ce _ (by decide)).trans ((bc _ (by decide)).trans bp))
  obtain ⟨u,other,gu,wq⟩ := origin_score_path B w Relax.old hg.matrix (vecW.bank ag (by decide)) addr hg.literals (by decide)
  have au := ag.trans (gu.mono (by decide))
  obtain ⟨v,cmp,uv,out⟩ := Relax.compare_path (keepPair gu (by decide) (by decide) val) wq ((au _ (by decide)).trans enabled)
  have keep : v 193=(zwidth w : ℤ) := (uv _ (by decide)).trans ((gu _ (by decide)).trans ((eg _ (by decide)).trans ((ce _ (by decide)).trans prior)))
  exact ⟨v,first.seq (width.seq (sc.seq (copy.seq (other.seq (cmp.seq (Physical.skip _)))))),
    (au.mono (by decide)).trans (uv.mono (by decide)),keep,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
