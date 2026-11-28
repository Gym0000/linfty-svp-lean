import LinftySVP.Layered.Impl.ReduceBasis.MVLoopTariffV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
open Algorithm Structured Kit ArrayKernel

private noncomputable def afterBody (body : Text) (a : Memory) : Memory := by
  classical
  exact if h : ∃ b, Physical body a b then Classical.choose h else a

private theorem after_of {t a b} (go : Physical t a b) : afterBody t a=b := by
  classical
  let h : ∃ z, Physical t a z := ⟨b,go⟩
  unfold afterBody
  rw [dif_pos h]
  exact (Classical.choose_spec h).same go

/-- The actual pre-visit memory at each increasing table index. The chosen
intermediate memory is unique wherever the typed visit returns. -/
noncomputable def visitEntry (t : Text) (u : Memory) : ℕ → Memory
  | 0 => evalBlock [.const 148 0,mov 149 187] u
  | j+1 => (evalBlock [inc 148,dec 149] (afterBody t (visitEntry t u j))).update ctl 1

theorem scan_trace (t : Text) (N : ℕ) (P : ℕ → Memory → Prop) (W : Finset ℕ)
    (iFree : 148∉W) (kFree : 149∉W) (oneFree : 45∉W)
    (stable : ∀ j {a b}, SameOutside controls a b → P j a → P j b)
    (visit : ∀ i : Fin N, ∀ a, P i.val a → a 148=(i.val : ℤ) → a 149=((N-i.val : ℕ) : ℤ) →
      ∃ b, Physical t a b ∧ SameOutside W a b ∧ P (i.val+1) b)
    (u : Memory) (start : P 0 u) (cap : u 187=(N : ℤ)) (zero : u 44=0) (one : u 45=1) :
    let atVisit := visitEntry t u
    (∀ i : Fin N, P i.val (atVisit i.val) ∧ atVisit i.val 148=(i.val : ℤ) ∧
      atVisit i.val 149=((N-i.val : ℕ) : ℤ)) ∧
    count (times 148 149 187 t) u=5+5*N+∑ i ∈ Finset.range N, count t (atVisit i) := by
  intro atVisit
  let tick : Ops := [inc 148,dec 149]
  let init : Ops := [.const 148 0,mov 149 187]
  let loop := Named.Stmt.whilePos (149 : R) (.seq t (Layered.block tick))
  let charges j := ∑ i ∈ Finset.range j, count t (atVisit i)
  have before : SameOutside controls u (atVisit 0) := evalBlock_frame (ops := init) (by
    simp [init,controls,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have entries (j : ℕ) (bound : j≤N) :
      P j (atVisit j) ∧ atVisit j 148=(j : ℤ) ∧ atVisit j 149=((N-j : ℕ) : ℤ) ∧ atVisit j 45=1 := by
    induction j with
    | zero =>
      refine ⟨stable _ before start,?_,?_,(before _ (by decide)).trans one⟩ <;>
        simp [atVisit,visitEntry,mov,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cap,zero]
    | succ j ih =>
      have h := ih (by omega)
      obtain ⟨v,run,fr,post⟩ := visit ⟨j,by omega⟩ _ h.1 h.2.1 h.2.2.1
      let m := evalBlock tick v
      have tail : SameOutside controls v (m.update ctl 1) :=
        (evalBlock_frame (d := controls) (ops := tick) (m := v) (by simp [tick,controls,inc,dec,writesIn,Named.Op.lower,bank,Op.writeAddress])).update (by decide) 1
      have next : atVisit (j+1)=m.update ctl 1 := by
        change _ = (evalBlock tick v).update ctl 1
        simp only [atVisit,visitEntry,after_of run,tick]
      rw [next]
      have unit := (fr _ oneFree).trans h.2.2.2
      refine ⟨stable _ tail post,?_,?_,(tail _ (by decide)).trans unit⟩ <;>
        simp [m,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,(fr _ iFree).trans h.2.1,(fr _ kFree).trans h.2.2.1,unit] <;> omega
  have suffix (rem j : ℕ) (eq : j+rem=N) :
      ∃ z, Physical loop (atVisit j) z ∧ charges j+count loop (atVisit j)=3+5*rem+charges N := by
    have h := entries j (by omega)
    induction rem generalizing j with
    | zero =>
      have e : j=N := by omega
      have off : ¬0<atVisit j 149 := by rw [h.2.2.1,e]; simp
      exact ⟨_,Physical.stop off,by rw [show count loop (atVisit j)=3 from stop off,e]; omega⟩
    | succ rem ih =>
      obtain ⟨v,run,_,_⟩ := visit ⟨j,by omega⟩ _ h.1 h.2.1 h.2.2.1
      have active : 0<atVisit j 149 := by rw [h.2.2.1]; omega
      have after := Physical.blockRun tick v (by simp [tick,inc,dec,Named.Op.lower])
      have next : atVisit (j+1)=(evalBlock tick v).update ctl 1 := by
        simp only [atVisit,visitEntry,after_of run,tick]
      obtain ⟨z,tail,bill⟩ := ih (j+1) (by omega) (entries _ (by omega))
      have each := run.seq after
      rw [next] at tail
      refine ⟨z,Physical.more active each tail,?_⟩
      rw [show loop=.whilePos (149 : R) (.seq t (Layered.block tick)) from rfl,whileMore active each tail,
        seq run after,Executed.block tick v (by simp [tick,inc,dec,Named.Op.lower])]
      have add : charges (j+1)=charges j+count t (atVisit j) := Finset.sum_range_succ _ j
      change charges j+(3+(count t (atVisit j)+2)+count loop ((evalBlock tick v).update ctl 1))=_
      rw [←next]; omega
  obtain ⟨_,tail,total⟩ := suffix N 0 (by simp)
  have initPath := Physical.blockRun init u (by simp [init,mov,Named.Op.lower])
  change Physical (Layered.block init) u (atVisit 0) at initPath
  refine ⟨fun i => ⟨(entries _ i.isLt.le).1,(entries _ i.isLt.le).2.1,(entries _ i.isLt.le).2.2.1⟩,?_⟩
  change count (.seq (Layered.block init) loop) u=_
  rw [seq initPath tail,Executed.block init u (by simp [init,mov,Named.Op.lower])]
  have nil : charges 0=0 := by simp [charges]
  change 2+count loop (atVisit 0)=5+5*N+charges N
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
