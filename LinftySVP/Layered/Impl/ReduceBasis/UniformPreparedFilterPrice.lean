import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
import LinftySVP.Layered.Impl.ReduceBasis.MVScoredFee
import LinftySVP.Layered.Impl.ReduceBasis.MVFilter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

noncomputable def priceWords {d} (z : Coeff d) (W ops pk : ℕ) :=
  max (coeffWords z) (max (W+zwidth z).size (billBudget (W+zwidth z) ops pk).width)

noncomputable def priceSteps {d} (z : Coeff d) (W ops pk : ℕ) :=
  SlideMemory.vectorFee d (zwidth z)+(1+((billBudget (W+zwidth z) ops pk).steps+0))

/-- Execute the same coefficient meter and charge for any prepared vector
register and any distinct width register below the saved basis width. -/
theorem pricedAt {d p T X : ℕ} (ptr out : R) (z : Coeff d) (W ops pk : ℕ)
    (hp : 112≤ptr.val) (ho : 112≤out.val) (upper : out.val<152) (ne : ptr.val≠out.val)
    (room : p+d≤T) (cap : 257≤T) (aw : T.size≤X) (words : priceWords z W ops pk≤X) :
    FragmentIn (seqs (pricedCoefficient ptr out)) (priceRegs out)
      (fun v => CoeffAt v p z ∧ v ptr.val=(p:ℤ) ∧ v rank.val=(d:ℤ) ∧ v wb.val=(W:ℤ) ∧ Literals v ∧ Ledger v ops pk)
      (fun u => Ledger u (ops+arithmeticFee (W+zwidth z)) (max pk (W+zwidth z))) ⟨priceSteps z W ops pk,T,X⟩ := by
  have dr : out.val ≠ rank.val := by change out.val≠161; omega
  apply runWithSpec (fun v h => coefficient_fee z ptr out v p W ops pk hp ho
    (fun eq => ne (congrArg Fin.val eq)) (by omega) dr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    (by omega) (by omega))
  rintro w fit v ⟨vec,base,dim,weight,lit,cash⟩
  change max (coeffWords z) (max (W+zwidth z).size (billBudget (W+zwidth z) ops pk).width)≤X at words
  obtain ⟨b,k,meter,kf,vb,sz⟩ := coeffWidthIn ptr out p T X z (by omega) (by omega) ne dr
    cap (Or.inr room) aw (by omega) w fit v ⟨lit,dim,base,vec⟩
  let add : I := .add widthArg wb out
  let a := (add.lower bank 0).eval b false
  have price : b 152=(W:ℤ) := (vb _ (by simp [locals,show ctl=256 from rfl]; omega)).trans weight
  have roomW := cap.trans fit.1
  have rd (n : ℕ) (le : n≤W+zwidth z) : addressBits n≤(w.env 0).width :=
    (Nat.size_le_size le).trans ((by omega : (W+zwidth z).size≤X).trans fit.2)
  have safe : safeOp w b (add.lower bank 0) := by
    simp [add,widthArg,wb,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,price,sz,
      (by omega),rd W (by omega),rd (zwidth z) (by omega)]; omega
  have ba : SameOutside {154} b a := (SameOutside.refl _ _).update (by decide : 154∈({154}:Finset ℕ)) _
  have arg : a widthArg.val=((W+zwidth z:ℕ):ℤ) := by
    simp [a,add,widthArg,wb,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,price,sz]
  have va : SameOutside (locals 155) v a :=
    (vb.mono (by intro x h; simp [locals] at h ⊢; omega)).trans (ba.mono (by decide))
  obtain ⟨u,j,bill,fee,_⟩ := chargeIn (W+zwidth z) ops pk w
    ⟨roomW,((le_max_right ..).trans ((le_max_right ..).trans words)).trans fit.2⟩
    a ⟨arg,cash.keep va (by decide) (by decide),local_literals va lit⟩
  refine ⟨u,_,meter.seq ((Steps.atom add (by simp [add,Named.Op.lower]) safe).seq (bill.seq (Steps.skip _ _))),?_⟩
  exact Nat.add_le_add kf (Nat.add_le_add_left (Nat.add_le_add_right fee 0) 1)

theorem pricedIn {d p T X : ℕ} (z : Coeff d) (W ops pk : ℕ) (room : p+d≤T) (cap : 257≤T)
    (aw : T.size≤X) (words : priceWords z W ops pk≤X) :
    FragmentIn (seqs (pricedCoefficient Filter.vec Filter.widthZ)) (priceRegs Filter.widthZ)
      (fun v => CoeffAt v p z ∧ v Filter.vec.val=(p:ℤ) ∧ v rank.val=(d:ℤ) ∧ v wb.val=(W:ℤ) ∧ Literals v ∧ Ledger v ops pk)
      (fun u => Ledger u (ops+arithmeticFee (W+zwidth z)) (max pk (W+zwidth z))) ⟨priceSteps z W ops pk,T,X⟩ :=
  pricedAt Filter.vec Filter.widthZ z W ops pk (by decide) (by decide) (by decide) (by decide) room cap aw words

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
