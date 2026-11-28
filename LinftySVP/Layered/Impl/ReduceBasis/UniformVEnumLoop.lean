import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumExtract
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumCore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private C5.pop_spec C5.PopSpec C5.slot from LinftySVP.Layered.Proofs.C5.Voronoi
set_option maxRecDepth 12000

private theorem foundIndex {m d} (B : Mat m d) (t : Point m) (A : Table d) {i q z}
    (event : (C5.popIndex B t A).out=some (i,q,z)) : i<A.size := by
  have spec := C5.pop_spec B t A
  rw [event] at spec
  have hit : A[i]?.join=some (z,true) := spec.1
  by_contra no
  simp [Array.getElem?_eq_none (by omega : A.size ≤ i)] at hit

structure EnumState (d : ℕ) where
  fuel : ℕ
  table : Table d
  ops : ℕ
  pk : ℕ

def enumNext {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (s : EnumState d) : EnumState d :=
  let head := C5.popIndex B t s.table
  match head.out with
  | none => ⟨0,s.table,s.ops+head.localOps,max s.pk head.peak⟩
  | some (i,q,z) =>
    let r := Enum.around B V t s.table i q z
    ⟨s.fuel-1,r.out,s.ops+head.localOps+r.localOps+Walk.lastFee (s.fuel-1),max (max s.pk head.peak) r.peak⟩

structure LoopInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (x : EnumState d) (a : Memory) : Prop where
  frame : Enum.Frame B t V p s tp vp zp dp tb n a
  capacity : x.table.size=n
  table : Slots.At x.table tb a
  fuel : a Enum.remaining.val=(x.fuel : ℤ)
  bill : MV.Ledger a x.ops x.pk

private def visit := seqs [Pop.body,.ifPos Pop.winner Enum.extract (op (.const Enum.remaining 0))]

private theorem enumStepU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (k ops pk : ℕ) :
    let x : EnumState d := ⟨k+1,A,ops,pk⟩
    let P := LoopInput B t V p s tp vp zp dp tb n
    Fragment visit (Enum.coreWrites d n zp dp tb) (P x) (P (enumNext B t V x)) := by
  intro x P
  by_cases cap : A.size=n
  swap; · exact UniformPreparedScore.vacuous (fun _ h => cap h.capacity)
  apply Path.certify
  intro a h
  let D := Enum.coreWrites d n zp dp tb
  let f := C5.popIndex B t A
  have sub : Pop.writes⊆D := (show Pop.writes⊆Enum.coreRegs by decide).trans Finset.subset_union_left
  obtain ⟨b,pop,ab,v⟩ := Path.run (popIndexU B t A p s tp tb ops pk) a
    (fun j => ⟨⟨(h j).frame.prices,(h j).table,(h j).frame.tablePtr,cap ▸ (h j).frame.cap⟩,(h j).bill⟩)
  have hb j := (h j).frame.keep ((ab j).mono sub)
  have tab j := (h j).table.keep (ab j) (by decide)
  have fuel j := (ab j Enum.remaining.val (by decide)).trans (h j).fuel
  cases event : f.out with
  | none =>
    have sel j : b j Pop.winner.val=0 := show Pop.Selected (b j) (none : Pop.Best d) from event ▸ (v j).1
    obtain ⟨c,set,bc,zero⟩ := Path.run (SlideSwitch.literal {196} Enum.remaining 0 (by decide) (fun _ => True)) b (fun _ => trivial)
    have branch := Path.no (r := Pop.winner) (t := Enum.extract) sel (by decide) set
    let E : Finset ℕ := {196,ctl}
    have be j := ((bc j).mono (by decide : _⊆E)).update (by decide : ctl∈E) 1
    have es : E⊆D := (show E⊆Enum.coreRegs by decide).trans Finset.subset_union_left
    refine ⟨_,pop.seq (branch.seq (Path.skip _)),fun j => ((ab j).mono sub).trans ((be j).mono es),?_⟩
    intro j
    have bill := (v j).2.2.keep (be j) (by decide) (by decide)
    simp only [P,x,enumNext,show (C5.popIndex B t A).out=none from event]
    exact ⟨(hb j).keep ((be j).mono es),cap,(tab j).keep (be j) (by decide),
      by simpa [Finsupp.update_apply,Enum.remaining,show ctl=256 from rfl] using zero j,bill⟩
  | some e =>
    obtain ⟨i,q,z⟩ := e
    let j0 : Fin A.size := ⟨i,foundIndex B t A event⟩
    have selected j : Pop.Selected (b j) (some (i,q,z)) := event ▸ (v j).1
    have loc j : Pop.Located tb d n (b j) := cap ▸ (v j).2.1
    have ptr j : b j Pop.winner.val=((Slots.atIndex tb d i+1 : ℕ) : ℤ) := popped_at (selected j) (loc j)
    obtain ⟨c,extract,bc,out⟩ := Path.run (extractU B t V p s tp vp zp dp tb n A cap j0 q z k (ops+f.localOps) (max pk f.peak)) b
      (fun j => ⟨⟨hb j,tab j,selected j,loc j⟩,fuel j,(v j).2.2⟩)
    have branch := Path.yes (r := Pop.winner) (s := op (.const Enum.remaining 0)) ptr (by positivity) extract
    refine ⟨_,pop.seq (branch.seq (Path.skip _)),fun j => ((ab j).mono sub).trans (bc j),?_⟩
    intro j
    simp only [P,x,enumNext,show (C5.popIndex B t A).out=some (i,q,z) from event,Nat.add_one_sub_one]
    exact ⟨(hb j).keep (bc j),(out j).2.1,(out j).1,(out j).2.2.1,(out j).2.2.2⟩

theorem enumerateLoopU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (fuel : ℕ) (A : Table d) (ops pk : ℕ) :
    let r := C5.enumerateLoop B V t fuel A
    Fragment Enum.loop (Enum.coreWrites d n zp dp tb) (LoopInput B t V p s tp vp zp dp tb n ⟨fuel,A,ops,pk⟩)
      (fun b => Slots.At r.out tb b ∧ r.out.size=n ∧ MV.Ledger b (ops+r.localOps) (max pk r.peak)) := by
  intro r
  let P := LoopInput B t V p s tp vp zp dp tb n
  let D := Enum.coreWrites d n zp dp tb
  have hc : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈Enum.coreRegs)
  have reset (x : EnumState d) (a : Memory) (h : P x a) : P x (a.update ctl 1) := by
    have fr := (SameOutside.refl {ctl} a).update (by simp : ctl∈({ctl} : Finset ℕ)) (1 : ℤ)
    exact ⟨h.frame.keep (fr.mono (Finset.singleton_subset_iff.mpr hc)),h.capacity,h.table.keep fr (by decide),
      (fr _ (by decide)).trans h.fuel,h.bill.keep fr (by decide) (by decide)⟩
  have dec (x : EnumState d) (pos : 0<x.fuel) : (enumNext B t V x).fuel<x.fuel := by
    cases e : (C5.popIndex B t x.table).out with
    | none => simpa [enumNext,e] using pos
    | some v => obtain ⟨i,q,z⟩ := v; simp only [enumNext,e]; omega
  have step (x : EnumState d) (pos : 0<x.fuel) : Fragment visit D (P x) (P (enumNext B t V x)) := by
    obtain ⟨k,A,ops,pk⟩ := x
    cases k with
    | zero => exact (Nat.not_lt_zero _ pos).elim
    | succ k => exact enumStepU B t V p s tp vp zp dp tb n A k ops pk
  let x : EnumState d := ⟨fuel,A,ops,pk⟩
  have lp := whileRuns Enum.remaining visit D P EnumState.fuel (enumNext B t V) hc
    (fun _ _ h => h.fuel) reset dec step x
  have go : Runs Enum.loop (P x) := by
    apply Runs.branch (z := (fuel : ℤ)) (fun _ h => h.fuel) (fun _ => Runs.fromFragment lp)
    intro _
    apply Runs.family
    intro a h
    exact scalarPath (op (inc ledger)) [(216,ops),(45,1)] a (by rfl)
      (fun j => ⟨(h j).bill.1,(h j).frame.input.literals.2.1,trivial⟩)
  exact go.withSpec (fun _ h => Enum.loop_path h.frame fuel A h.capacity h.table ops pk h.fuel h.bill)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
