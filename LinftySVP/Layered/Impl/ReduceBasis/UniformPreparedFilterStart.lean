import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBitLength
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBilling

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MV.Filter
set_option linter.unusedSimpArgs false

/-- The complete buffer layout reads four initial words. Its largest address
value is the one-past end of the accepted output. -/
theorem filterBuffersIn (a d n : ℕ) :
    FragmentIn Filter.buffers bufferRegs (fun v => v arena.val=(a : ℤ) ∧ v rank.val=(d : ℤ) ∧ v count.val=(n : ℤ) ∧ Literals v)
      (fun u => Registers u a d (2*n) ∧ u Sort.src.val=(keysAt a d (2*n) : ℤ) ∧
        u Sort.dst.val=(auxAt a d (2*n) : ℤ) ∧ u accepted.val=(endAt a d (2*n) : ℤ) ∧
        u number.val=0 ∧ u bitsMax.val=1) ⟨13,257,(max 257 (endAt a d (2*n))).size⟩ := by
  apply flatWithSpec _ (fun v h => buffers_path v h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w cap wide v ⟨pa,dim,ct,lit⟩
  let T := max 257 (endAt a d (2*n))
  have lim : a+4*n*d+d+12*n ≤ T := by
    have e := end_value a d n
    dsimp [Filter.footprint] at e
    unfold T; rw [e]; apply le_trans _ (le_max_right ..); omega
  have rd (j : ℕ) (hj : j≤T) : bits (j:ℤ) ≤ (w.env 0).width := (Nat.size_le_size hj).trans wide
  have rdA (j : ℕ) (hj : j≤T) : addressBits j ≤ (w.env 0).width := (Nat.size_le_size hj).trans wide
  change v 168=_ at pa
  change v 161=_ at dim
  change v 167=_ at ct
  simp [Filter.buffers,mov,zero,arena,rank,count,signed,diff,Sort.n,Sort.src,Sort.dst,addr,aux,past,accepted,number,bitsMax,
    safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,operands,Finsupp.update_apply,pa,dim,ct,lit.1]
  all_goals repeat' apply And.intro
  all_goals try simp only [← Int.natCast_mul, ← Int.natCast_add]
  all_goals first | exact rd 0 (by omega) | exact rd 1 (by unfold T; omega) |
    (apply rdA; omega) | (apply rd; omega) |
    (apply rdA; ring_nf at lim ⊢; omega) | (apply rd; ring_nf at lim ⊢; omega) |
    (apply (Nat.size_le_size _).trans wide; change _ ≤ T; ring_nf at lim ⊢; omega) | omega

private def sortOps : Ops := [inc 140,.add 141 Sort.n one,.mul 140 140 141,.add 142 bitsMax rank,
  .add 142 142 two,.mul 142 142 142,.mul 142 142 142,.mul 142 142 142,.const 143 64,
  .mul 142 142 143,.mul 140 140 142,.add ledger ledger 140]

private def sortArgs (n d b ops : ℕ) : List (ℕ × ℤ) :=
  [(45,1),(46,2),(140,n.size),(161,d),(206,n),(207,b),(216,ops)]

noncomputable def sortChargeWords (n d b ops : ℕ) :=
  max (max 2 n.size) (blockWords sortOps (sortArgs n d b ops))

theorem filterSortChargeIn (n d b ops pk : ℕ) :
    FragmentIn sortCharge sortFeeRegs
      (fun v => v Sort.n.val=(n:ℤ) ∧ v rank.val=(d:ℤ) ∧ v bitsMax.val=(b:ℤ) ∧ Literals v ∧ MV.Ledger v ops pk)
      (fun u => MV.Ledger u (ops+sortingFee n b d) pk)
      ⟨21+5*n.size,257,sortChargeWords n d b ops⟩ := by
  apply runWithSpec (fun v h => sort_fee_path n d b ops pk v h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  rintro w fit v ⟨ct,dim,old,lit,cash⟩
  obtain ⟨oneW,payW⟩ := max_le_iff.mp fit.2
  obtain ⟨a,k,first,fee,va,nn⟩ := bitLengthIn Sort.n 140 (n:ℤ) w ⟨fit.1,oneW⟩ v ⟨lit,ct⟩
  have val : a 140=(n.size:ℤ) := nn
  have stored : ∀ p ∈ sortArgs n d b ops, a p.1=p.2 := by
    intro p h
    simp only [sortArgs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [(va _ (by dsimp only; decide)).trans lit.2.1,(va _ (by dsimp only; decide)).trans lit.2.2,val,(va _ (by dsimp only; decide)).trans dim,
      (va _ (by dsimp only; decide)).trans ct,(va _ (by dsimp only; decide)).trans old,(va _ (by dsimp only; decide)).trans cash.1]
  have sameKeys : registerKeys (sortArgs n d b ops) = {45,46,140,161,206,207,216} := rfl
  have tail := scalarBlockRun sortOps (sortArgs n d b ops) a (by rw [sameKeys]; decide)
    (by simp [sortOps,inc,Named.Op.lower]) stored w fit.1 payW
  refine ⟨_,_,first.seq (tail.seq (Steps.skip _ _)),?_⟩
  change k≤9+5*n.size at fee
  change k+(12+0)≤21+5*n.size
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
