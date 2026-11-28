import LinftySVP.Layered.Impl.ReduceBasis.MVExactChunkLinksV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def countParts : List Text := [SlideWorkspace.move 55 1,SlideWorkspace.get 1 152,
  SlideWorkspace.get 9 153,op (.sub 154 152 153),
  .ifPos 154 (SlideWorkspace.put 54 153) (SlideWorkspace.put 54 152),SlideWorkspace.get 54 234]

def countWrites (fp : ℕ) : Finset ℕ := {152,153,154,155,234,ctl,fp+54,fp+55}
local macro "count_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp [show ctl=256 from rfl] <;> omega))
local macro "count_sub" : tactic => `(tactic|
  (intro i h; simp [countWrites] at h ⊢; omega))

private theorem countTest (d n : ℕ) :
    Rule (op (.sub 154 152 153)) {154} [reg 152 d,reg 153 n] [scalar 154 ((d:ℤ)-n)] := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro u v h g
    simp [SlideMemory.Known,reg] at h g
    simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2,g.1,g.2]
  · intro u h
    simp [SlideMemory.Known,reg] at h ⊢
    exact ⟨by simpa [Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton u 154 (u 152-u 153),
      by simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]⟩

private theorem chooseLeft (fp d n : ℕ) (hf : 257<fp) :
    Rule (.ifPos 154 (writeParent 54 153) (writeParent 54 152)) {155,fp+54,ctl}
      [reg 14 fp,reg 152 d,reg 153 n,scalar 154 ((d:ℤ)-n)] [field fp 54 (min d n)] := by
  let P := SlideMemory.Known [reg 14 fp,reg 152 d,reg 153 n,scalar 154 ((d:ℤ)-n)]
  have g (u : Memory) (h : P u) : u 154=(d:ℤ)-n := (scalar_holds ..).mp h.2.2.2.1
  by_cases lt : n<d
  · rw [min_eq_right lt.le]
    apply Fragment.yes (x := (d:ℤ)-n) (by omega) g
    apply SlideCount.retain ((write_parent fp 54 n 153 (by decide)).weaken (P' := P)
      (fun _ h => ⟨h.1,h.2.2.1,trivial⟩) (fun _ => id)) ?_ (fun _ _ _ _ out => out)
    intro i h; simp at *; tauto
  · rw [min_eq_left (by omega : d≤n)]
    apply Fragment.no (x := (d:ℤ)-n) (by omega) g (by simp)
    · intro u h
      simpa [SlideMemory.Known,field,Finsupp.update_apply,show fp+54≠ctl by change fp+54≠256; omega] using h
    · apply SlideCount.retain ((write_parent fp 54 d 152 (by decide)).weaken (P' := P)
        (fun _ h => ⟨h.1,h.2.1,trivial⟩) (fun _ => id)) ?_ (fun _ _ _ _ out => out)
      intro i h; simp at *; tauto

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· count_reads); (· count_sub)))
theorem countdown_uniform (fp d n : ℕ) (hf : 257<fp) :
    PaidRule (code (seqs countParts)) (countWrites fp) [reg 14 fp,field fp 1 d,field fp 9 n]
      [field fp 55 d,field fp 54 (min d n),reg 234 (min d n)] 22 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs [code (SlideWorkspace.move 55 1),readParent 1 152,readParent 9 153,
    op (.sub 154 152 153),.ifPos 154 (writeParent 54 153) (writeParent 54 152),readParent 54 234]) _ _ _
  apply beginRule
  adv (move_parent fp 55 1 d hf)
  adv (read_parent fp 1 d 152 hf)
  adv (read_parent fp 9 n 153 hf)
  adv (countTest d n)
  adv (chooseLeft fp d n hf)
  adv (read_parent fp 54 (min d n) 234 hf)
  exact finishRule (by count_reads)

private theorem run_assoc {α β γ : Type} (s : Run α) (f : α → Run β) (g : β → Run γ) :
    ((s >>= f) >>= g) = (s >>= fun x => f x >>= g) := by
  simp [Bind.bind,Nat.add_assoc,List.append_assoc,max_assoc]

private theorem fold_snoc {α β : Type} (f : β → α → Run β) (xs : List α) (x : α) (a : β) :
    (xs++[x]).foldlM f a = (xs.foldlM f a >>= fun b => f b x) := by
  induction xs generalizing a with
  | nil => simp [List.foldlM,Bind.bind,Pure.pure,C5.paid]
  | cons y ys ih =>
    simp only [List.cons_append,List.foldlM_cons,run_assoc]
    simp_rw [ih]

/-- The next iteration uses exactly the next descending rank in the frozen
prefix, including the concatenation of both runs' occurrence logs. -/
theorem prefix_succ {m d} (B : Mat m d) (i : ℕ) (lt : i<d) :
    conditionPrefix B (i+1) = (conditionPrefix B i >>= fun U => conditionAt B U (d-i)) := by
  let xs := (List.range d).reverse
  have len : xs.length=d := by simp [xs]
  have atIndex : xs[i]'(by omega)=d-1-i := by
    simp [xs,List.getElem_reverse]
  simp only [conditionPrefix]
  change (lll B >>= fun U => (xs.take (i+1)).foldlM _ U) = _
  rw [List.take_succ_eq_append_getElem (by omega : i<xs.length)]
  simp_rw [fold_snoc]
  rw [atIndex,show d-1-i+1=d-i by omega,run_assoc]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
