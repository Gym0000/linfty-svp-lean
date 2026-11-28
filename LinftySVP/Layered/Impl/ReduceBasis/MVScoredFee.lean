import LinftySVP.Layered.Impl.ReduceBasis.MVOriginScore
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerPorts

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def pricedCoefficient (ptr result : R) : List Text := [coeffWidth ptr result,op (.add widthArg wb result),charge]
def priceRegs (out : R) := locals 67 ∪ {out.val,154} ∪ billWrites

theorem coefficient_fee {d} (z : Coeff d) (ptr out : R) (v : Memory) (p W ops pk : ℕ) (ph : 112≤ptr.val)
    (oh : 112≤out.val) (diff : ptr≠out) (safe : out.val≠152) (notRank : out.val≠rank.val) (data : CoeffAt v p z) (arg : v ptr.val=(p : ℤ))
    (dim : v rank.val=(d : ℤ)) (wide : v wb.val=(W : ℤ)) (lit : Literals v) (cash : Ledger v ops pk)
    (ofee : out.val≠216) (opeak : out.val≠217) :
    ∃ u, Physical (seqs (pricedCoefficient ptr out)) v u ∧ SameOutside (priceRegs out) v u ∧
      Ledger u (ops+arithmeticFee (W+zwidth z)) (max pk (W+zwidth z)) := by
  obtain ⟨b,width,vb,actual⟩ := coeffWidth_path ptr out p z v (by omega) (by omega) (fun eq => diff (Fin.ext eq)) notRank
    lit dim arg data
  let add : I := .add widthArg wb out
  let a := (add.lower bank 0).eval b false
  obtain ⟨addRun, ba⟩ := Physical.atomFrame add b 154
  have pre (i : R) (large : 112 ≤ i.val) (no : i.val≠out.val) := vb i.val (by
    have := i.isLt; simp [locals,no,show ctl=256 from rfl]; omega)
  have weight : b 152=(W : ℤ) := (pre wb (by decide) (Ne.symm safe)).trans wide
  have result : a widthArg.val=((W+zwidth z : ℕ) : ℤ) := by
    simp [a,add,widthArg,wb,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,weight,actual]
  let F := locals 67 ∪ ({out.val,154} : Finset ℕ)
  have va : SameOutside F v a := (vb.mono (by
    intro x h; simp [F,locals] at h ⊢; omega)).trans (ba.mono (by simp [F]))
  have refs : Literals a := ⟨(va 44 (by simp [F,locals,show ctl=256 from rfl]; omega)).trans lit.1,
    (va 45 (by simp [F,locals,show ctl=256 from rfl]; omega)).trans lit.2.1,(va 46 (by simp [F,locals,show ctl=256 from rfl]; omega)).trans lit.2.2⟩
  have meter := cash.keep va (by change 216∉F; simp [F,locals,Ne.symm ofee,show ctl=256 from rfl]) (by change 217∉F; simp [F,locals,Ne.symm opeak,show ctl=256 from rfl])
  obtain ⟨u,bill,au,paid⟩ := charge_path a _ _ _ result meter refs
  exact ⟨_,width.seq (addRun.seq (bill.seq (Physical.skip _))),(va.mono Finset.subset_union_left).trans (au.mono Finset.subset_union_right),paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
