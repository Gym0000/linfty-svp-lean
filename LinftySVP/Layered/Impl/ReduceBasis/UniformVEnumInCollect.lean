import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumIn
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSlotBounds
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Proofs.C5.WidthsExplicitTail

/-! `Enum.collect` with the explicit budget `collectBudget`: every address
is below the end of the packed output, every operand is an address, a slot
tag or a stored coefficient word. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem constIn (r : R) (z : ℤ) (T X : ℕ) (cap : 257 ≤ T) (zw : bits z ≤ X) (P : Memory → Prop) :
    FragmentIn (op (.const r z)) {r.val} P (fun v => v r.val=z) ⟨1,T,X⟩ := by
  intro w fit u _
  have high := cap.trans fit.1
  have safe : safeOp w u ((Named.Op.const r z).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,r.isLt.trans high,zw.trans fit.2]
  refine ⟨_,_,Steps.atom _ (by simp [Named.Op.lower]) safe,le_rfl,?_,?_⟩
  · simpa [Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton u r.val z
  · simp [Named.Op.lower,bank,Op.eval]

theorem incIn (r : R) (n T X : ℕ) (cap : 257 ≤ T) (nw : n+1 ≤ T) (addrW : T.size ≤ X) (ne : r.val≠45) :
    FragmentIn (op (inc r)) {r.val} (fun u => u r.val=(n : ℤ) ∧ u 45=1)
      (fun v => v r.val=((n+1 : ℕ) : ℤ)) ⟨1,T,X⟩ := by
  rintro w fit u ⟨rv,oneV⟩
  have high := cap.trans fit.1
  have rd (k : ℕ) (le : k ≤ T) : bits (k : ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (addrW.trans fit.2)
  have nW : bits ((n : ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using rd (n+1) nw
  have safe : safeOp w u ((Named.Op.add r r MV.one).lower bank 0) := by
    simp [safeOp,MV.one,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,rv,oneV,r.isLt.trans high,
      show addressBits n ≤ _ from rd n (by omega),show bits (1 : ℤ) ≤ _ from rd 1 (by omega),nW]
    all_goals omega
  refine ⟨_,_,Steps.atom (inc r) (by simp [inc,Named.Op.lower]) safe,le_rfl,?_,?_⟩
  · simpa [inc,Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton u r.val _
  · simp [inc,MV.one,Named.Op.lower,bank,Op.eval,rv,oneV]

theorem appendIn {d} (p out T X : ℕ) (z : Coeff d) (L : List (Coeff d)) (high : 257<p) (sep : p+1+d≤out)
    (cap : 257 ≤ T) (endAt : out+(L.length+1)*d ≤ T) (lenT : L.length+1 ≤ T) (addrW : T.size ≤ X)
    (vals : ∀ i, bits (z i) ≤ X) :
    FragmentIn Enum.appendText (Enum.appendRegs ∪ words (out+L.length*d) d)
      (fun a => a 150=(p : ℤ) ∧ a Enum.output.val=(out : ℤ) ∧ a Enum.length.val=(L.length : ℤ) ∧
        a rank.val=(d : ℤ) ∧ Literals a ∧ CoeffAt a (p+1) z ∧ Packed a out L)
      (fun u => u Enum.length.val=((L.length+1 : ℕ) : ℤ) ∧ Packed u out (L++[z]))
      ⟨3+(SlideMeasure.cost d 6+(1+0)),T,X⟩ := by
  apply UniformPrepared.runWithSpec (fun a h => Enum.append_path p out z L a high sep h.2.2.2.2.2.1 h.2.2.2.2.2.2
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)
  rintro w fit a ⟨ptr,dest,len,rk,lit,src,_⟩
  change a 198=_ at dest
  change a 199=_ at len
  change a 161=_ at rk
  let k := out+L.length*d
  have e : (L.length+1)*d=L.length*d+d := Nat.succ_mul _ _
  have hk : 257<k := by dsimp [k]; omega
  have hiT : 257 ≤ w.hi := cap.trans fit.1
  have rd (n : ℕ) (le : n ≤ T) : bits (n : ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (addrW.trans fit.2)
  have w1 : bits ((p : ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using rd (p+1) (by omega)
  have w2 : bits ((L.length : ℤ)*d) ≤ (w.env 0).width := by simpa only [Nat.cast_mul] using rd (L.length*d) (by omega)
  have w3 : bits ((out : ℤ)+L.length*d) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_mul] using rd (out+L.length*d) (by omega)
  let os : Ops := [.add 151 150 MV.one,.mul 195 Enum.length rank,.add 195 Enum.output 195]
  have safe : safeBlock w os a := by
    simp [os,MV.one,Enum.length,Enum.output,rank,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,ptr,dest,len,rk,lit.2.1,w1,w2,w3,
      show addressBits p ≤ _ from rd p (by omega),show addressBits out ≤ _ from rd out (by omega),
      show addressBits L.length ≤ _ from rd _ (by omega),show addressBits d ≤ _ from rd d (by omega),
      show bits (1 : ℤ) ≤ _ from rd 1 (by omega)]
    all_goals omega
  let b := evalBlock os a
  have ab : SameOutside {151,195} a b := evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have b151 : b 151=((p+1 : ℕ) : ℤ) := by
    simp [b,os,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,lit.2.1]
  have b195 : b 195=(k : ℤ) := by
    simp [b,k,os,MV.one,Enum.length,Enum.output,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      ptr,dest,len,rk,lit.2.1]
  have blit := local_literals (ab.mono (by decide : ({151,195} : Finset ℕ) ⊆ locals 196)) lit
  obtain ⟨c,j,copy,fee,bc,_⟩ := UniformPrepared.copyIn 195 151 k (p+1) T X z hk (by decide) (by decide)
    (Or.inr (Or.inl (by dsimp [k]; omega))) (Or.inr (by omega)) (by dsimp [k]; omega) addrW vals w fit b
    ⟨b195,b151,(ab 161 (by decide)).trans rk,blit,src.bank ab (by decide)⟩
  have c199 : c 199=(L.length : ℤ) := (outside_cursor hk bc Enum.length (by decide)).trans ((ab _ (by decide)).trans len)
  have c45 : c 45=1 := (vector_literals hk bc blit).2.1
  obtain ⟨_,l,bump,hl,_,_⟩ := incIn Enum.length L.length T X cap lenT addrW (by decide) w fit c ⟨c199,c45⟩
  refine ⟨_,_,(Steps.block os safe).seq (copy.seq (bump.seq (Steps.skip _ _))),?_⟩
  change j ≤ SlideMeasure.cost d 6 at fee
  change l ≤ 1 at hl
  change os.length+(j+(l+0)) ≤ 3+(SlideMeasure.cost d 6+(1+0))
  simp only [os,List.length_cons,List.length_nil]
  omega

theorem mem_tableValues {d} (A : Table d) (i : Fin A.size) {z : Coeff d} {b : Bool} (h : A[i]=some (z,b)) :
    z∈tableValues A := by
  unfold tableValues
  exact List.mem_filterMap.mpr ⟨A[i],by simp,by simp [h]⟩

theorem tag_bits {d} (e : Option (Coeff d × Bool)) : bits (Pop.tag e) ≤ 2 := by
  rcases e with _|⟨_,_|_⟩ <;> simp only [Pop.tag] <;> decide

theorem tableSize_le_top {tb d n T : ℕ} (room : tb + n * (d + 1) ≤ T) : n ≤ T := by
  have positive : n ≤ n * (d + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos d)
  omega

theorem slotIndex_bounds {tb d n T : ℕ} (i : Fin n) (room : tb + n * (d + 1) ≤ T) :
    tb ≤ Slots.atIndex tb d i.val ∧ Slots.atIndex tb d i.val + 1 + d ≤ T ∧ i.val ≤ T := by
  have row := Nat.mul_le_mul_right (d + 1) i.isLt
  rw [Nat.succ_mul] at row
  exact ⟨Nat.le_add_right .., by dsimp [Slots.atIndex]; omega, i.isLt.le.trans (tableSize_le_top room)⟩

def stepFee (d : ℕ) : ℕ := 3+(1+((1+(3+(SlideMeasure.cost d 6+(1+0))))+0))

theorem collectStepIn {d} (A : Table d) (tb out T X : ℕ) (sep : tb+A.size*(d+1)≤out) (hp : 257<tb)
    (cap : 257 ≤ T) (endAt : out+A.size*d ≤ T) (addrW : T.size ≤ X)
    (vals : ∀ z∈tableValues A, ∀ i, bits (z i) ≤ X) (i : Fin A.size) :
    FragmentIn Enum.collectStep (Enum.collectBodyRegs ∪ words out (A.size*d))
      (fun a => UniformVEnum.CollectInput A tb out a ∧ a 148=(i.val : ℤ) ∧
        a 199=((Enum.emitted A i.val).length : ℤ) ∧ Packed a out (Enum.emitted A i.val))
      (fun v => v 199=((Enum.emitted A (i.val+1)).length : ℤ) ∧ Packed v out (Enum.emitted A (i.val+1)))
      ⟨stepFee d,T,X⟩ := by
  let L := Enum.emitted A i.val
  let next := Enum.emitted A (i.val+1)
  let k := Slots.atIndex tb d i.val
  let W := Enum.collectBodyRegs ∪ words out (A.size*d)
  have il := i.isLt
  have ⟨low, kEnd, iEnd⟩ := slotIndex_bounds i sep
  have kh : 257 < k := hp.trans_le low
  have outT : out ≤ T := by omega
  have bound : L.length ≤ i.val := Enum.emitted_bound A i.val
  have lenRow : (L.length+1)*d ≤ A.size*d := Nat.mul_le_mul_right d (by omega)
  have sizeT : A.size ≤ T := (tableSize_le_top sep).trans outT
  have rd (n : ℕ) (le : n ≤ T) : n.size ≤ X := (Nat.size_le_size le).trans addrW
  -- slot address
  let P0 (a : Memory) := UniformVEnum.CollectInput A tb out a ∧ a 148=(i.val : ℤ) ∧ a 199=(L.length : ℤ) ∧
    Packed a out L
  let P1 (a : Memory) := UniformVEnum.CollectInput A tb out a ∧ a 199=(L.length : ℤ) ∧ Packed a out L ∧ a 150=(k : ℤ)
  let tag := Pop.tag A[i]
  have tagW : bits tag ≤ X := (tag_bits A[i]).trans ((rd 257 cap).trans' (by decide))
  let P2 (a : Memory) := P1 a ∧ a flag.val=tag
  have keepIn {a b : Memory} (h : UniformVEnum.CollectInput A tb out a) {E : Finset ℕ} (sub : E⊆Enum.collectRegs)
      (fr : SameOutside E a b) : UniformVEnum.CollectInput A tb out b :=
    h.keep sep ((fr.mono sub).mono Finset.subset_union_left)
  have keepP {a b : Memory} (h : Packed a out L) {E : Finset ℕ} (sub : ∀ j∈E, j<257) (fr : SameOutside E a b) :
      Packed b out L :=
    h.keep fr (fun j hj hE => by have := sub j hE; have := (Finset.mem_Ico.mp hj).1; omega)
  have e1 : FragmentIn (Slots.entry 150 148) W P0 P1 ⟨3,T,X⟩ := by
    apply ((UniformPrepared.slotEntryIn 150 148 tb d i.val T X (by decide) cap addrW (show k ≤ T by omega) (by omega) (iEnd.trans outT)).weaken
      (P' := P0) (fun a h => ⟨h.1.table,h.1.rank,h.2.1,h.1.literals.2.1⟩) (fun _ => id)).retain
      ((by decide : ({48,(150 : R).val} : Finset ℕ)⊆Enum.collectBodyRegs).trans Finset.subset_union_left)
    intro a b h fr out
    exact ⟨keepIn h.1 (by decide) fr,(fr 199 (by decide)).trans h.2.2.1,keepP h.2.2.2 (by decide) fr,out⟩
  have e2 : FragmentIn (op (.load flag 150)) W P1 P2 ⟨1,T,X⟩ := by
    apply ((UniformPrepared.loadAtIn flag 150 k T X tag cap (by omega) (rd k (by omega))
      tagW).weaken
      (P' := P1) (fun a h => ⟨h.2.2.2,Pop.slot_tag (h.1.cells.entries i)⟩) (fun _ => id)).retain
      ((by decide : ({flag.val} : Finset ℕ)⊆Enum.collectBodyRegs).trans Finset.subset_union_left)
    intro a b h fr out
    exact ⟨⟨keepIn h.1 (by decide) fr,(fr 199 (by decide)).trans h.2.1,keepP h.2.2.1 (by decide) fr,
      (fr 150 (by decide)).trans h.2.2.2⟩,out⟩
  let F := 1+(3+(SlideMeasure.cost d 6+(1+0)))
  let Q (v : Memory) := v 199=(next.length : ℤ) ∧ Packed v out next
  have ctlW : ctl∈W := Finset.mem_union_left _ (by decide)
  have e3 : FragmentIn (.ifPos flag Enum.appendText .skip) W P2 Q ⟨F,T,X⟩ := by
    cases eq : A[i] with
    | none =>
      have rest : next=L := by rw [show next=Enum.emitted A (i.val+1) from rfl,Enum.emitted_next,eq]; simp [L]
      have sk := (FragmentIn.skip W Q).weaken (P' := P2) (fun a h => by show a 199=(next.length : ℤ) ∧ Packed a out next; rw [rest]; exact ⟨h.1.2.1,h.1.2.2.1⟩) (fun _ => id)
      apply (FragmentIn.no (x := 0) (by decide) (fun a h => by simpa [tag,eq,Pop.tag] using h.2) ctlW ?_ sk).widen
        (by simp only [Budget.join,Physical.control,F]; omega) (by simp only [Budget.join,Physical.control]; omega)
        (by simp only [Budget.join,Physical.control,max_le_iff]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩)
      intro u h
      have f := (SameOutside.refl {ctl} u).update (by simp : ctl∈({ctl} : Finset ℕ)) (1 : ℤ)
      exact ⟨(f 199 (by decide)).trans h.1,h.2.keep f
        (by intro l hl; have := (Finset.mem_Ico.mp hl).1; simp [show ctl=256 from rfl]; omega)⟩
    | some e =>
      obtain ⟨z,live⟩ := e
      have rest : next=L++[z] := by rw [show next=Enum.emitted A (i.val+1) from rfl,Enum.emitted_next,eq]; rfl
      have zv : ∀ j, bits (z j) ≤ X := vals z (mem_tableValues A i eq)
      have scope : words (out+L.length*d) d⊆words out (A.size*d) := by
        intro l hl; simp [words] at hl ⊢; rw [Nat.succ_mul] at lenRow; omega
      have ap := (appendIn k out T X z L kh kEnd cap (by omega) (by omega) addrW zv).weaken (P' := P2)
        (fun a h => ⟨h.1.2.2.2,h.1.1.output,h.1.2.1,h.1.1.rank,h.1.1.literals,by
          have s := h.1.1.cells.entries i; rw [eq] at s; exact Or.inr ⟨by omega,s.2⟩,h.1.2.2.1⟩)
        (fun v h => by show v 199=(next.length : ℤ) ∧ Packed v out next; rw [rest]; simpa [Enum.length] using h)
      have ap' := ap.retain (E := W) (Finset.union_subset
        ((show Enum.appendRegs⊆Enum.collectBodyRegs from Finset.subset_insert ..).trans Finset.subset_union_left)
        (scope.trans Finset.subset_union_right)) (fun _ _ _ _ h => h)
      have pos : 0<tag := by simp only [tag,eq,Pop.tag]; cases live <;> decide
      apply (FragmentIn.yes pos (fun a h => h.2) ap').widen (by simp only [Budget.join,Physical.control,F]; omega)
        (by simp only [Budget.join,Physical.control]; omega)
        (by simp only [Budget.join,Physical.control,max_le_iff]; exact ⟨tagW,le_rfl⟩)
  have all := e1.seq (e2.seq (e3.seq (FragmentIn.skip W Q)))
  exact all.widen (by simp [Budget.join,stepFee,F]) (by simp [Budget.join]) (by simp [Budget.join])

theorem collectIn {d} (A : Table d) (tb out T X : ℕ) (sep : tb+A.size*(d+1)≤out) (hp : 257<tb)
    (cap : 257 ≤ T) (endAt : out+A.size*d ≤ T) (addrW : T.size ≤ X)
    (vals : ∀ z∈tableValues A, ∀ i, bits (z i) ≤ X) :
    FragmentIn Enum.collect (Enum.collectRegs ∪ words out (A.size*d)) (UniformVEnum.CollectInput A tb out)
      (fun v => v Enum.length.val=((tableValues A).length : ℤ) ∧ Packed v out (tableValues A))
      ⟨1+(SlideMeasure.cost A.size (stepFee d)+0),T,X⟩ := by
  let D := Enum.collectRegs ∪ words out (A.size*d)
  let W := Enum.collectBodyRegs ∪ words out (A.size*d)
  let I (k : ℕ) (a : Memory) := UniformVEnum.CollectInput A tb out a ∧ a 199=((Enum.emitted A k).length : ℤ) ∧
    Packed a out (Enum.emitted A k)
  have wd : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable k {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : I k a) : I k b :=
    ⟨h.1.keep sep (f.mono (Finset.subset_union_left.trans Finset.subset_union_left)),(f 199 (by decide)).trans h.2.1,
      h.2.2.keep f (by intro j hj; have := (Finset.mem_Ico.mp hj).1; simp [cursors,show ctl=256 from rfl]; omega)⟩
  have row (i : Fin A.size) : FragmentIn Enum.collectStep W
      (fun u => I i.val u ∧ u 148=(i.val : ℤ) ∧ u 149=((A.size-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1))
      ⟨stepFee d,T,X⟩ := by
    apply ((collectStepIn A tb out T X sep hp cap endAt addrW vals i).weaken
      (fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩) (fun _ => id)).retain (by rfl)
    intro a b h fr v
    exact ⟨h.1.1.keep sep (fr.mono wd),v⟩
  have free (i : ℕ) (e : i=148 ∨ i=149 ∨ i=45) : i∉W := by
    rcases e with rfl|rfl|rfl <;> simp [W,Enum.collectBodyRegs,Enum.appendRegs,vecTemps,locals,words,
      show ctl=256 from rfl] <;> omega
  have oneW : 1 ≤ X := (Nat.size_le_size (by omega : 1 ≤ T)).trans addrW
  have lp := FragmentIn.times 148 149 slots Enum.collectStep A.size (stepFee d) T X I W (by decide) (by decide)
    (by decide) (by decide) (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) (fun k _ _ => stable k) cap
    (max_le oneW ((Nat.size_le_size ((tableSize_le_top sep).trans (by omega))).trans addrW)) row
  have start : FragmentIn (op (.const Enum.length 0)) D (UniformVEnum.CollectInput A tb out)
      (fun a => I 0 a ∧ a slots.val=(A.size : ℤ) ∧ a 44=0 ∧ a 45=1) ⟨1,T,X⟩ := by
    have sub : ({Enum.length.val} : Finset ℕ)⊆D := (show {199}⊆Enum.collectRegs by decide).trans Finset.subset_union_left
    apply (constIn Enum.length 0 T X cap (Nat.zero_le _) _).retain sub
    intro a b h fr v
    have hb := h.keep sep (fr.mono sub)
    exact ⟨⟨hb,by simpa [Enum.emitted,Enum.length] using v,by intro i; exact Fin.elim0 i⟩,hb.size,hb.literals.1,hb.literals.2.1⟩
  have path := start.seq ((lp.retain (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) wd)
    (fun _ _ _ _ h => h)).seq (FragmentIn.skip D _))
  exact (path.weaken (fun _ => id) (fun _ h => by simpa [Enum.length] using h.2)).widen le_rfl
    (by simp [Budget.join]) (by simp [Budget.join])

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
