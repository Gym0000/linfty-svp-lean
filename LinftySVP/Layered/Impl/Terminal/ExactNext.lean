import LinftySVP.Layered.Impl.Terminal.ExactNavigation
import LinftySVP.Layered.Impl.Terminal.ContinueHeader

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
theorem exact_next (d : GroupView w n L R) (report : Bool) {m : Memory} {i k fee dst len B : ℕ} {xs : List Radix.Record}
    (env : GroupCount.Priced.Limits w d.tables.spill n (d.stop+xs.length) L d.storage.records fee B)
    (values : GroupCount.Priced.Values w (d.stop+xs.length) B xs) (target : dst ≤ w.hi)
    (page : Heap d m) (suffix : Remainder d fee dst xs m) (base : m 0=w.ptr) (head : m w.ptr=(len : ℤ))
    (loc : d.tables.spill=w.ptr+len+1) (success : m 25=0) (phase : m (d.tables.spill+4)=(if report then 2 else 1))
    (resume : report=true → i ≤ d.lefts.length ∧ k+1 ≤ d.maxRank ∧ m (d.tables.spill+24)=((d.first+i : ℕ):ℤ) ∧
      m (d.tables.spill+25)=(d.position k : ℤ)) :
    let a := if report then i else 0
    let j := if report then k+1 else 0
    ∃ u t, Steps w terminalNext m u t ∧ ScanOutcome d fee dst xs (d.pairsFrom a j) (d.potential a j*rowCost n+61) t m u := by
  intro a j
  let sp := d.tables.spill
  have low : 257 < sp := d.tables.low
  have room := env.spill
  have cap : 256 < w.hi := by change sp+44 ≤ w.hi at room; omega
  let t := evalBlock Machine.stopTest m
  obtain ⟨start,f,off⟩ := continue_header (w := w) success cap
  let ph : ℕ := if report then 2 else 1
  have read : t (w.ptr+len+1+4)=(ph : ℤ) := by
    rw [← loc,f _ (by simp; omega),phase]; cases report <;> rfl
  obtain ⟨prefix_,g,R,mode,flag⟩ := next_gate ((f 0 (by decide)).trans base) ((f _ (by have := w.above; simp; omega)).trans head)
    read (by cases report <;> decide) (by omega)
  let v := evalBlock Report.testOps t
  have fg := f.union_trans g
  have stable (i : ℕ) (lo : d.tables.spill ≤ i) : v i=m i := fg i (by simp [phaseRegs]; omega)
  have view := page.keep (fun i lo _ _ => stable i lo)
  have tail := suffix.heap_keep stable
  have saved : Bootstrap.Restored d.tables.spill v := loc.symm ▸ R
  have pos : v 120=(if report then 2 else 1) := by cases report <;> exact mode
  have use : v 121=(if report then 1 else 0) := by cases report <;> simpa [ph] using flag
  obtain ⟨u,h,route,out⟩ := exact_choose d report env values target view tail saved pos use (i := i) (k := k) (fun ok => by
    obtain ⟨ib,kb,r,p⟩ := resume ok; exact ⟨ib,kb,(stable _ (by omega)).trans r,(stable _ (by omega)).trans p⟩)
  have last := Steps.ifFalse (r := (120 : Fin 256)) (a := Machine.set 4 0) (by change ¬0 < t 120; change t 120=0 at off; omega) cap
    (show bits (t 120) ≤ _ from off ▸ Nat.zero_le _) (prefix_.seq (route.seq (Steps.skip w u)))
  have regs : ({8,120}:Finset ℕ) ∪ phaseRegs ⊆ navRegs := by decide
  have nav := fg.mono (regs.trans (Finset.subset_union_left (s₂ := mutableSlots d.tables.spill)))
  change ScanOutcome d fee dst xs (d.pairsFrom a j) (d.potential a j*rowCost n+45) h v u at out
  have end_ := (out.prepend (j := 0) (new := d.potential a j*rowCost n+45) nav (by omega)).control
  exact ⟨_,_,start.seq last,end_.reprice (by change (2+(1+(11+(h+0))+2))+_ ≤ 0+h+_; omega)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
