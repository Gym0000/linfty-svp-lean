import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumRelaxValues
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReps
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

structure CollectInput {d} (A : Table d) (tb out : ℕ) (u : Memory) : Prop where
  cells : Slots.At A tb u
  table : u MV.table.val=(tb : ℤ)
  output : u Enum.output.val=(out : ℤ)
  rank : u MV.rank.val=(d : ℤ)
  size : u slots.val=(A.size : ℤ)
  literals : Literals u

theorem CollectInput.keep {d A tb out a b} (h : @CollectInput d A tb out a) (sep : tb+A.size*(d+1)≤out)
    (fr : SameOutside (Enum.collectRegs ∪ words out (A.size*d)) a b) : CollectInput A tb out b := by
  have hp := h.cells.above
  have reg (r : R) (free : r.val∉Enum.collectRegs) := fr r.val (by have := r.isLt; simp [words,free]; omega)
  refine ⟨h.cells.untouched fr ?_,(reg MV.table (by decide)).trans h.table,(reg Enum.output (by decide)).trans h.output,
    (reg MV.rank (by decide)).trans h.rank,(reg slots (by decide)).trans h.size,(reg zero (by decide)).trans h.literals.1,
    (reg one (by decide)).trans h.literals.2.1,(reg two (by decide)).trans h.literals.2.2⟩
  intro j hit
  have range := Finset.mem_Ico.mp hit
  have no : j∉Enum.collectRegs := fun x => by
    have le := (show Enum.collectRegs⊆Face.bankArea by decide) x
    simp [Face.bankArea] at le; omega
  simp [words,no]; omega

private theorem appendU {d} (p out : ℕ) (z : Coeff d) (L : List (Coeff d)) (high : 257<p) (sep : p+1+d≤out) :
    Fragment Enum.appendText (Enum.appendRegs ∪ words (out+L.length*d) d)
      (fun a => a 150=(p : ℤ) ∧ a Enum.output.val=(out : ℤ) ∧ a Enum.length.val=(L.length : ℤ) ∧
        a rank.val=(d : ℤ) ∧ Literals a ∧ CoeffAt a (p+1) z ∧ Packed a out L)
      (fun u => u Enum.length.val=((L.length+1 : ℕ) : ℤ) ∧ Packed u out (L++[z])) := by
  apply Path.fragment (fun a h => Enum.append_path p out z L a high sep h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.1
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)
  intro a h
  let k := out+L.length*d
  have hk : 257<k := by dsimp [k]; omega
  let os : Ops := [.add 151 150 one,.mul 195 Enum.length rank,.add 195 Enum.output 195]
  let b j := evalBlock os (a j)
  have initial : Path (block os) a b := by
    apply Path.block (det := by simp [os,Named.Op.lower])
    intro l j
    simp [os,one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,(h l).1,(h j).1,(h l).2.1,(h j).2.1,(h l).2.2.1,(h j).2.2.1,
      (h l).2.2.2.1,(h j).2.2.2.1,(h l).2.2.2.2.1.2.1,(h j).2.2.2.2.1.2.1]
  have ab j : SameOutside {151,195} (a j) (b j) :=
    evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let P (a : Memory) := a 195=(k : ℤ) ∧ a 151=((p+1 : ℕ) : ℤ) ∧ a rank.val=(d : ℤ) ∧ Literals a ∧ CoeffAt a (p+1) z
  have pb j : P (b j) := by
    have a199 : a j 199=(L.length : ℤ) := (h j).2.2.1
    have a198 : a j 198=(out : ℤ) := (h j).2.1
    have a161 : a j 161=(d : ℤ) := (h j).2.2.2.1
    refine ⟨?_,?_,(ab j _ (by decide)).trans (h j).2.2.2.1,local_literals ((ab j).mono (by decide : _⊆locals 196))
      (h j).2.2.2.2.1,(h j).2.2.2.2.2.1.bank (ab j) (by decide)⟩ <;>
      simp [b,os,k,one,Enum.length,rank,Enum.output,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        a199,a198,a161,(h j).1,(h j).2.2.2.2.1.2.1]
  obtain ⟨c,cp,bc,_⟩ := Path.run (UniformPreparedVector.copyZU 195 151 k (p+1) z hk (by decide) (by decide)
    (Or.inr (by omega)) (Or.inr (Or.inl (by dsimp [k]; omega))) P (fun _ h => h.1) (fun _ h => h.2.1)
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2)) b pb
  obtain ⟨u,inc⟩ := scalarPath (seqs [op (inc Enum.length)]) [(199,L.length),(45,1)] c (by rfl)
    (fun j => ⟨(outside_cursor hk (bc j) Enum.length (by decide)).trans ((ab j _ (by decide)).trans (h j).2.2.1),
      (vector_literals hk (bc j) (pb j).2.2.2.1).2.1,trivial⟩)
  exact ⟨_,initial.seq (cp.seq inc)⟩

private theorem collectStepU {d} (A : Table d) (tb out : ℕ) (sep : tb+A.size*(d+1)≤out)
    (hp : 257<tb) (i : Fin A.size) :
    let L := Enum.emitted A i.val
    let next := Enum.emitted A (i.val+1)
    Fragment Enum.collectStep (Enum.collectBodyRegs ∪ words out (A.size*d))
      (fun a => CollectInput A tb out a ∧ a 148=(i.val : ℤ) ∧ a 199=(L.length : ℤ) ∧ Packed a out L)
      (fun v => v 199=(next.length : ℤ) ∧ Packed v out next) := by
  intro L next
  apply Path.certify
  intro a h
  let k := Slots.atIndex tb d i.val
  have kh : 257<k := by dsimp [k,Slots.atIndex]; omega
  have endK : k+1+d≤out := by have := (Finset.mem_Ico.mp (Slots.member tb i (Nat.le_refl d))).2; dsimp [k]; omega
  obtain ⟨b,base,ab,ptr⟩ := Path.run (slotEntryU 150 148 tb d i.val (by decide)) a
    (fun j => ⟨(h j).1.table,(h j).1.rank,(h j).2.1,(h j).1.literals.2.1⟩)
  let tag := Pop.tag A[i]
  obtain ⟨c,ld,bc,label⟩ := Path.run (loadU flag 150 k tag) b
    (fun j => ⟨ptr j,Pop.slot_tag (((h j).1.cells.keep (ab j) (by decide)).entries i)⟩)
  let E : Finset ℕ := {47,48,150}
  let W := Enum.collectBodyRegs ∪ words out (A.size*d)
  have ac j : SameOutside E (a j) (c j) := ((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))
  have eW : E⊆W := (show E⊆Enum.collectBodyRegs by decide).trans Finset.subset_union_left
  have length j := (ac j 199 (by decide)).trans (h j).2.2.1
  have data j := (h j).2.2.2.keep (ac j) (by intro l hl; have := (Finset.mem_Ico.mp hl).1; simp [E]; omega)
  cases eq : A[i] with
  | none =>
    have rest : next=L := by rw [show next=Enum.emitted A (i.val+1) from rfl,Enum.emitted_next,eq]; simp [L]
    have no := Path.no (r := flag) (t := Enum.appendText) label (by simp [tag,eq,Pop.tag]) (Path.skip c)
    have f j := (SameOutside.refl {ctl} (c j)).update (by simp : ctl∈({ctl} : Finset ℕ)) (1 : ℤ)
    refine ⟨_,base.seq (ld.seq (no.seq (Path.skip _))),fun j => ((ac j).mono eW).update (Finset.mem_union_left _ (by decide)) 1,?_⟩
    intro j
    rw [rest]
    exact ⟨(f j 199 (by decide)).trans (length j),(data j).keep (f j)
      (by intro l hl; have := (Finset.mem_Ico.mp hl).1; simp [show ctl=256 from rfl]; omega)⟩
  | some e =>
    obtain ⟨z,live⟩ := e
    have old j := (((h j).1.cells.keep (ac j) (by decide)).entries i)
    have v j : CoeffAt (c j) (k+1) z := by have s := old j; rw [eq] at s; exact Or.inr ⟨by omega,s.2⟩
    obtain ⟨u,append,cu,res⟩ := Path.run (appendU k out z L kh endK) c
      (fun j => ⟨(bc j 150 (by decide)).trans (ptr j),(ac j _ (by decide)).trans (h j).1.output,length j,
        (ac j _ (by decide)).trans (h j).1.rank,local_literals ((ac j).mono (by decide : E⊆locals 151)) (h j).1.literals,
        v j,data j⟩)
    have on := Path.yes (r := flag) (s := .skip) label (by cases live <;> simp [tag,eq,Pop.tag]) append
    have bound : L.length ≤ i.val := Enum.emitted_bound A i.val
    have lim := Nat.mul_le_mul_right d (show L.length+1≤A.size by have := i.isLt; omega)
    rw [Nat.succ_mul] at lim
    have scope : words (out+L.length*d) d⊆words out (A.size*d) := by intro l hl; simp [words] at hl ⊢; omega
    have rest : next=L++[z] := by rw [show next=Enum.emitted A (i.val+1) from rfl,Enum.emitted_next,eq]; rfl
    exact ⟨_,base.seq (ld.seq (on.seq (Path.skip _))),fun j => ((ac j).mono eW).trans
      ((cu j).mono (Finset.union_subset_union (Finset.subset_insert ..) scope)),fun j => by simpa [rest,Enum.length] using res j⟩

theorem collectU {d} (A : Table d) (tb out : ℕ) (sep : tb+A.size*(d+1)≤out) :
    Fragment Enum.collect (Enum.collectRegs ∪ words out (A.size*d)) (CollectInput A tb out)
      (fun v => v Enum.length.val=((tableValues A).length : ℤ) ∧ Packed v out (tableValues A)) := by
  by_cases hp : 257<tb
  swap; · exact UniformPreparedScore.vacuous (fun _ h => hp h.cells.above)
  let D := Enum.collectRegs ∪ words out (A.size*d)
  let W := Enum.collectBodyRegs ∪ words out (A.size*d)
  let I (k : ℕ) (a : Memory) := CollectInput A tb out a ∧ a 199=((Enum.emitted A k).length : ℤ) ∧ Packed a out (Enum.emitted A k)
  have wd : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have stable k {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : I k a) : I k b :=
    ⟨h.1.keep sep (f.mono (Finset.subset_union_left.trans Finset.subset_union_left)),(f 199 (by decide)).trans h.2.1,
      h.2.2.keep f (by intro j hj; have := (Finset.mem_Ico.mp hj).1; simp [cursors,show ctl=256 from rfl]; omega)⟩
  have row (i : Fin A.size) : Fragment Enum.collectStep W
      (fun u => I i.val u ∧ u 148=(i.val : ℤ) ∧ u 149=((A.size-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    apply SlideCount.retain ((collectStepU A tb out sep hp i).weaken (fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩) (fun _ => id)) (by rfl)
    intro a b h fr v
    exact ⟨h.1.1.keep sep (fr.mono wd),v⟩
  have free (i : ℕ) (e : i=148 ∨ i=149 ∨ i=45) : i∉W := by
    rcases e with rfl|rfl|rfl <;> simp [W,Enum.collectBodyRegs,Enum.appendRegs,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
  have lp := UniformSupport.times 148 149 slots Enum.collectStep A.size I W (by decide) (by decide) (by decide)
    (by decide) (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) (fun k _ _ => stable k) row
  have start : Fragment (op (.const Enum.length 0)) D (CollectInput A tb out)
      (fun a => I 0 a ∧ a slots.val=(A.size : ℤ) ∧ a 44=0 ∧ a 45=1) := by
    have sub : ({199} : Finset ℕ)⊆D := (show {199}⊆Enum.collectRegs by decide).trans Finset.subset_union_left
    apply SlideCount.retain (SlideSwitch.literal {199} Enum.length 0 (by decide) _) sub
    intro a b h fr v
    have hb := h.keep sep (fr.mono sub)
    exact ⟨⟨hb,by simpa [Enum.emitted,Enum.length] using v,by intro i; exact Fin.elim0 i⟩,hb.size,hb.literals.1,hb.literals.2.1⟩
  have path := start.seq ((SlideCount.retain lp (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) wd)
    (fun _ _ _ _ h => h)).seq (SlideSwitch.skip D _))
  exact path.weaken (fun _ => id) (fun _ h => by simpa [Enum.length] using h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
