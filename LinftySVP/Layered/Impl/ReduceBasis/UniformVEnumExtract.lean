import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumNeighbors
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumPop
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumExtract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

structure MarkInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (i : Fin A.size) (q : ℚ) (z : Coeff d) (a : Memory) : Prop where
  frame : Enum.Frame B t V p s tp vp zp dp tb n a
  cells : Slots.At A tb a
  selected : Pop.Selected a (some (i.val,q,z))
  located : Pop.Located tb d n a

theorem settleU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (cap : A.size=n) (i : Fin A.size) (q : ℚ) (z : Coeff d) :
    let k := Slots.atIndex tb d i.val
    Fragment (seqs Enum.settleParts) (Enum.settleWrites d zp k) (MarkInput B t V p s tp vp zp dp tb n A i q z)
      (fun e => Slots.At (A.setIfInBounds i.val (some (z,false))) tb e ∧ CoeffAt e zp z ∧
        e Relax.u.val=(zp : ℤ) ∧ Rational.Pair e 182 q) := by
  intro k
  by_cases room : 257<zp ∧ zp+d≤dp ∧ dp+d≤tb
  swap; · exact UniformPreparedScore.vacuous (fun _ h => room ⟨h.frame.layout.above,h.frame.layout.residual,h.frame.ordered⟩)
  have hi := room.1
  have low : tb≤k := Nat.le_add_right ..
  have kh : 257<k := by omega
  apply Path.fragment (fun _ h => Enum.settle_path h.frame A cap h.cells i q z h.selected h.located)
  intro a h
  let K (a : Memory) := a current.val=(zp : ℤ) ∧ a Pop.winner.val=((k+1 : ℕ) : ℤ) ∧ a rank.val=(d : ℤ) ∧
    Literals a ∧ CoeffAt a (k+1) z
  have need j : K (a j) := by
    obtain ⟨l,e,ptr,v⟩ := Enum.locate (h j).located (h j).selected
    exact ⟨(h j).frame.currentPtr,by simpa only [k,e] using ptr,(h j).frame.input.matrix.columns,(h j).frame.input.literals,
      by simpa only [k,e] using v⟩
  obtain ⟨b,copy,ab,_⟩ := Path.run (UniformPreparedVector.copyZU current Pop.winner zp (k+1) z hi (by decide) (by decide)
    (Or.inr (by omega)) (Or.inr (Or.inr (by omega))) K (fun _ h => h.1) (fun _ h => h.2.1)
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2)) a need
  have rg j (r : R) (rh : 120≤r.val) := outside_cursor hi (ab j) r rh
  have win j : b j 146=((k+1 : ℕ) : ℤ) := (rg j Pop.winner (by decide)).trans (need j).2.1
  have cp j : b j 169=(zp : ℤ) := (rg j current (by decide)).trans (h j).frame.currentPtr
  have num j : b j 144=q.num := (rg j Pop.score (by decide)).trans (h j).selected.2.1.num
  have den j : b j 145=(q.den : ℤ) := (rg j 145 (by decide)).trans (h j).selected.2.1.den
  have lit j := vector_literals hi (ab j) (h j).frame.input.literals
  have mark : Path (block Enum.settleOps) b (fun j => evalBlock Enum.settleOps (b j)) := by
    apply Path.block (det := by simp [Enum.settleOps,mov,qmov,Named.Op.lower])
    intro l j
    simp (disch := omega) [Enum.settleOps,addr,Pop.winner,one,mov,zero,Relax.u,current,Relax.lo,Pop.score,qmov,
      blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
      win,num,den,cp,(lit l).1,(lit j).1,(lit l).2.1,(lit j).2.1]
  exact ⟨_,copy.seq (mark.seq (Path.skip _))⟩

theorem extractU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (cap : A.size=n) (i : Fin A.size) (q : ℚ) (z : Coeff d) (k ops pk : ℕ) :
    let r := V.foldlM (C5.relax B t z q) (A.setIfInBounds i.val (some (z,false)))
    Fragment Enum.extract (Enum.coreWrites d n zp dp tb)
      (fun a => MarkInput B t V p s tp vp zp dp tb n A i q z a ∧ a Enum.remaining.val=((k+1 : ℕ) : ℤ) ∧ MV.Ledger a ops pk)
      (fun e => Slots.At r.out tb e ∧ r.out.size=n ∧ e Enum.remaining.val=(k : ℤ) ∧
        MV.Ledger e (ops+r.localOps+Walk.lastFee k) (max pk r.peak)) := by
  intro r
  let key := Slots.atIndex tb d i.val
  let W := Enum.coreWrites d n zp dp tb
  have mem : key∈Enum.tableWords d n tb := by
    change key∈words tb (n*(d+1))
    rw [←cap]; simpa only [key,Nat.add_zero] using Slots.member tb i (k := 0) (Nat.zero_le d)
  have scope : Enum.settleWrites d zp key⊆W := by
    intro l hit
    rcases Finset.mem_union.mp hit with reg|heap
    · exact Finset.mem_union_left _ ((show Enum.settleRegs⊆Enum.coreRegs by decide) reg)
    · rcases Finset.mem_union.mp heap with z|h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ z)
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ mem))
  apply Path.fragment (fun _ h => Enum.extract_path h.1.frame A cap h.1.cells i q z h.1.selected h.1.located
    k ops pk h.2.1 h.2.2)
  intro a h
  obtain ⟨b,mark,ab,out⟩ := Path.run (settleU B t V p s tp vp zp dp tb n A cap i q z) a (fun j => (h j).1)
  have hb j := (h j).1.frame.keep ((ab j).mono scope)
  have rg j (r : R) (free : r.val∉Enum.settleRegs) : b j r.val=a j r.val := by
    have f := (h j).1.frame
    have := f.layout.above; have := f.layout.residual; have := f.ordered
    have low : tb≤key := Nat.le_add_right ..
    exact ab j _ (by have := r.isLt; simp [Enum.settleWrites,words,free]; omega)
  have cash j : MV.Ledger (b j) ops pk := ⟨(rg j ledger (by decide)).trans (h j).2.2.1,(rg j peak (by decide)).trans (h j).2.2.2⟩
  obtain ⟨c,ns,bc,v⟩ := Path.run (neighborsU B t V p s tp vp zp dp tb n z q (A.setIfInBounds i.val (some (z,false)))
    (by simpa using cap) ops pk) b (fun j => ⟨⟨hb j,(out j).2.1,(out j).2.2.1,(out j).2.2.2⟩,(out j).1,cash j⟩)
  have hc j := (hb j).keep ((bc j).mono (Enum.neighbor_sub ..))
  obtain ⟨u,close⟩ := scalarPath (seqs (countFee Enum.remaining)) [(196,((k+1 : ℕ) : ℤ)),(45,1),(216,((ops+r.localOps : ℕ) : ℤ))] c
    (by rfl) (fun j => ⟨((hb j).neighbor_reg (bc j) Enum.remaining (by decide)).trans ((rg j Enum.remaining (by decide)).trans (h j).2.1),
      (hc j).input.literals.2.1,(v j).2.2.1,trivial⟩)
  have pre := Path.append (xs := Enum.settleParts) (ys := [Enum.neighbors]) mark (ns.seq (Path.skip _))
  exact ⟨_,Path.append (xs := Enum.settleParts++[Enum.neighbors]) (ys := countFee Enum.remaining) pre close⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
