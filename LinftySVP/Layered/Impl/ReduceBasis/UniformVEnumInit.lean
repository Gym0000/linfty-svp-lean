import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumRelax
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumScale
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrom

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

theorem buffersU (p m d : ℕ) : Fragment buffers {49,169,170,171}
    (fun a => a arena.val=(p : ℤ) ∧ a rows.val=(m : ℤ) ∧ a rank.val=(d : ℤ) ∧ Literals a)
    (fun b => b current.val=(p : ℤ) ∧ b MV.residual.val=((p+d : ℕ) : ℤ) ∧ b trial.val=((p+d+2*m : ℕ) : ℤ)) :=
  scalarU _ [(168,p),(160,m),(161,d),(44,0)] (by rfl) (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,trivial⟩)
    (fun a h => array_buffers a p m d h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem addressesU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp (zp+d)) :
    Fragment Enum.addresses Enum.prepRegs (fun a => Face.Input B t V p s tp vp a ∧ a arena.val=(zp : ℤ))
      (fun b => Enum.Frame B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d) (2^d) b ∧
        b MV.residual.val=((zp+d : ℕ) : ℤ) ∧ b Enum.output.val=(Enum.valuesBase zp m d (2^d) : ℤ)) := by
  apply Path.fragment (fun _ h => Enum.addresses_path h.1 lay h.2)
  intro a h
  obtain ⟨b,buf,ab,ptrs⟩ := Path.run (buffersU zp m d) a
    (fun j => ⟨(h j).2,(h j).1.matrix.height,(h j).1.matrix.columns,(h j).1.literals⟩)
  have hb j := CVP.keep_input (h j).1 (ab j) (by decide) (by decide)
  obtain ⟨c,pow,bc,n⟩ := Path.run (powerTwoU rank slots d (by decide) (by decide)) b
    (fun j => ⟨(hb j).matrix.columns,(hb j).literals⟩)
  have hc j := CVP.keep_input (hb j) (bc j) (by decide) (by decide)
  let tail := seqs [block [.add table trial rank,.add addr rank one,.mul addr slots addr,.add Enum.output table addr]]
  obtain ⟨u,finish⟩ := scalarPath tail [(171,((zp+d+2*m : ℕ) : ℤ)),(161,d),(45,1),(187,((2^d : ℕ) : ℤ))] c (by rfl)
    (fun j => ⟨(bc j _ (by decide)).trans (ptrs j).2.2,(hc j).matrix.columns,(hc j).literals.2.1,n j,trivial⟩)
  exact ⟨_,buf.seq (pow.seq finish)⟩

theorem seedU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (z : Coeff d) (A : Table d) (inside : C5.parity z<A.size) :
    let k := Slots.atIndex tb d (C5.parity z)
    Fragment Enum.seedCurrent (Enum.seedRegs ∪ words k (d+1))
      (fun a => Enum.Frame B t V p s tp vp zp dp tb n a ∧ CoeffAt a zp z ∧ Slots.At A tb a)
      (fun b => Slots.At (A.setIfInBounds (C5.parity z) (some (z,true))) tb b) := by
  intro k
  by_cases room : 257<zp ∧ zp+d≤dp ∧ dp+d≤tb
  swap; · exact UniformPreparedScore.vacuous (fun _ h => room ⟨h.1.layout.above,h.1.layout.residual,h.1.ordered⟩)
  have hi := room.1
  have low : tb≤k := Nat.le_add_right ..
  apply Path.fragment (fun _ h => Enum.seed_path h.1 z h.2.1 A h.2.2 inside)
  intro a h
  obtain ⟨b,key,ab,id⟩ := Path.run (keyU z current 191 zp hi) a
    (fun j => ⟨(h j).1.currentPtr,(h j).1.input.matrix.columns,(h j).1.input.literals,(h j).2.1⟩)
  obtain ⟨c,address,bc,ptr⟩ := Path.run (slotEntryU 192 191 tb d (C5.parity z) (by decide)) b
    (fun j => ⟨(ab j _ (by decide)).trans (h j).1.tablePtr,(ab j _ (by decide)).trans (h j).1.input.matrix.columns,
      id j,(ab j _ (by decide)).trans (h j).1.input.literals.2.1⟩)
  have ac j : SameOutside Enum.seedRegs (a j) (c j) := ((ab j).mono (by decide : _⊆Enum.seedRegs)).trans ((bc j).mono (by decide))
  obtain ⟨u,copy⟩ := (tagCopyU current (by decide) (by decide) z zp k hi (by omega)).use c (fun j =>
    ⟨ptr j,(ac j _ (by decide)).trans (h j).1.currentPtr,(ac j _ (by decide)).trans (h j).1.input.matrix.columns,
      local_literals ((ac j).mono (by decide : Enum.seedRegs⊆locals 193)) (h j).1.input.literals,
      (h j).2.1.bank (ac j) (by decide)⟩)
  refine ⟨_,(key.seq (address.seq copy)).congr ?_⟩
  intro pc
  simp only [Enum.seedCurrent,tagCopy,seqs,List.foldr_cons,List.foldr_nil,block,op,
    Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,List.append_nil,
    List.append_assoc,Nat.add_zero,Nat.add_assoc]
  rfl

theorem seedBillU (d ops pk : ℕ) :
    Fragment (block Enum.seedBill) {49,196,216}
      (fun c => c slots.val=((2^d : ℕ) : ℤ) ∧ c rank.val=(d : ℤ) ∧ Literals c ∧ MV.Ledger c ops pk)
      (fun e => MV.Ledger e (ops+Enum.setupFee d) pk ∧ e Enum.remaining.val=((2^d : ℕ) : ℤ)) := by
  apply scalarU _ [(187,((2^d : ℕ) : ℤ)),(161,d),(45,1),(44,0),(216,ops)] (by change (Scalar.check _ ([187,161,45,44,216] : List ℕ).toFinset).isSome=true; decide +kernel)
    (fun _ h => ⟨h.1,h.2.1,h.2.2.1.2.1,h.2.2.1.1,h.2.2.2.1,trivial⟩)
  intro a h
  let b := evalBlock Enum.seedBill a
  have st := Physical.blockRun Enum.seedBill a (by simp [Enum.seedBill,mov,inc,Named.Op.lower])
  have fr : SameOutside {49,196,216} a b := evalBlock_frame (by simp [Enum.seedBill,Enum.remaining,aux,ledger,
    mov,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have n : a 187=((2^d : ℕ) : ℤ) := h.1
  have dm : a 161=(d : ℤ) := h.2.1
  have amount : a 216=(ops : ℤ) := h.2.2.2.1
  refine ⟨_,st,fr,⟨?_,(fr _ (by decide)).trans h.2.2.2.2⟩,?_⟩ <;>
    simp [b,Enum.seedBill,Enum.setupFee,Enum.remaining,aux,slots,ledger,rank,inc,one,mov,zero,evalBlock,
      Named.Op.lower,bank,Op.eval,Finsupp.update_apply,n,dm,amount,h.2.2.1.1,h.2.2.1.2.1] <;> ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
