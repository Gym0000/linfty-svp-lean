import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterRecords
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReps
import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork
import LinftySVP.Layered.Impl.ReduceBasis.MVResidual
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRational

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

theorem setPairIn (dst idx src : R) (pt j T X : ℕ) (q : ℚ) (hi : 257<pt)
    (dh : 49<dst.val) (sh : 49<src.val) (sd : (src+1).val=src.val+1)
    (space : pt+2*j+2≤T) (aw : T.size≤X) (qw : Rational.Width q X) :
    FragmentIn (setQ dst idx src) {48,49,pt+2*j,pt+2*j+1}
      (fun v => v dst.val=(pt:ℤ) ∧ v idx.val=(j:ℤ) ∧ Rational.Pair v src.val q ∧ v 45=1)
      (fun u => Rational.Pair u (pt+2*j) q) ⟨5,T,X⟩ := by
  apply runWithSpec (fun v h => setQ_path dst idx src pt j q v hi dh sh sd h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w fit v ⟨ptr,ix,value,oneV⟩
  let os : Ops := [.add aux idx idx,.add aux dst aux]
  let a := evalBlock os v
  have cap : 257≤w.hi := (by omega : 257≤T).trans fit.1
  have rd (n : ℕ) (hn : n≤T) : addressBits n≤(w.env 0).width := (Nat.size_le_size hn).trans (aw.trans fit.2)
  have sum : bits ((j:ℤ)+j)≤(w.env 0).width := by
    rw [← Int.natCast_add]; exact rd _ (by omega)
  have safe : safeBlock w os v := by
    simp [os,aux,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,Op.eval,
      ptr,ix,show dst.val≠49 by omega,rd pt (by omega),rd j (by omega),sum,idx.isLt.trans cap,dst.isLt.trans cap] <;> omega
  have va : SameOutside {49} v a := evalBlock_frame (by simp [os,aux,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have pos : a aux.val=((pt+2*j:ℕ):ℤ) := by
    simp [a,os,aux,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show dst.val≠49 by omega,ptr,ix]; ring
  have data := keepPair va (by simp; omega : src.val∉({49}:Finset ℕ)) (by simp; omega) value
  have put := writePairSafe aux src (pt+2*j) T X q (by omega) space sh sd aw qw w fit.1 fit.2 a pos ((va 45 (by decide)).trans oneV) data
  exact ⟨_,_,Steps.block (os++qwrite aux src) (safeAppend _ _ safe put),le_refl _⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
