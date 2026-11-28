import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 ConditionBank ReturningHorizonBounds SlideSteps

def fixedOps : Ops → Memory → Prop
  | [],_ => True
  | o::os,u => FixedAccess o u ∧ fixedOps os ((o.lower bank 0).eval u false)

private theorem atomFixed {o : I} {u : Memory} (det : ∀ r, o.lower bank 0≠.fairBit r)
    (address : FixedAccess o u) : PlacedFixed (.atom o) u 1 := by
  intro s mem on p placed j hj x hx live i read
  obtain rfl : j=0 := by omega
  have same : x=s := (PMF.mem_support_pure_iff _ _).mp hx
  subst x
  have op : p[s.pc]?=some (o.lower bank 0).instruction := by
    simpa [fragment,locations,Event.instruction,Named.Stmt.lower] using
      placed 0 (by simp [fragment,locations,Named.Stmt.lower])
  obtain rfl := Option.some.inj (read.symm.trans op)
  rw [mem]
  cases o <;> first | trivial | (simpa [indirect,FixedAccess,Named.Op.lower,bank,Op.instruction] using address) | exact False.elim (det _ rfl)

theorem blockFixed {os : Ops} {u : Memory} (det : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r)
    (good : fixedOps os u) : PlacedFixed (Layered.block os) u os.length := by
  induction os generalizing u with
  | nil => intro _ _ _ _ _ j hj; contradiction
  | cons o os ih =>
    have d := det o List.mem_cons_self
    let b := blockBudget [o] u
    have safe := safeOfFit [o] u (by intro a ha; obtain rfl := List.mem_singleton.mp ha; exact d) b.window b.fits_window
    simpa only [Layered.block,List.length_cons,Nat.add_comm 1] using
      (atomFixed d good.1).seq (Steps.atom o d safe.2.1) (ih (fun a ha => det a (List.mem_cons_of_mem _ ha)) good.2)

structure FixedPiece (t : Text) (P Q : Memory → Prop) : Prop where
  run : ∀ u, P u → ∃ v, Physical t u v ∧ Q v ∧ ∀ {w j}, Steps w t u v j → PlacedFixed t u j

theorem FixedPiece.block (os : Ops) (P Q : Memory → Prop) (det : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r)
    (h : ∀ u, P u → fixedOps os u ∧ Q (evalBlock os u)) : FixedPiece (Layered.block os) P Q := by
  refine ⟨fun u pre => ⟨_,Physical.blockRun os u det,(h u pre).2,?_⟩⟩
  intro w j go
  rw [←Executed.of_steps go,Executed.block os u det]
  exact blockFixed det (h u pre).1

theorem FixedPiece.seq {a b P Q S} (f : FixedPiece a P Q) (g : FixedPiece b Q S) : FixedPiece (.seq a b) P S := by
  refine ⟨fun u hu => ?_⟩
  obtain ⟨v,phys,mid,left⟩ := f.run u hu
  obtain ⟨z,ret,post,right⟩ := g.run v mid
  refine ⟨z,phys.seq ret,post,?_⟩
  obtain ⟨_,runA⟩ := physicalStepsAtCount phys
  obtain ⟨_,runB⟩ := physicalStepsAtCount ret
  intro _ _ go
  rw [←Executed.of_steps go,Executed.seq phys ret]
  exact (left runA).seq runA (right runB)

theorem FixedPiece.skip (P : Memory → Prop) : FixedPiece .skip P P :=
  ⟨fun u h => ⟨u,Physical.skip u,h,fun {w j} st => by
    rw [unique_steps st (Steps.skip w u)]; intro _ _ _ _ _ i hi; omega⟩⟩

theorem FixedPiece.congr {a b P Q} (eq : Grid.Link.Equiv a b) (f : FixedPiece a P Q) : FixedPiece b P Q := by
  refine ⟨fun u hu => ?_⟩
  obtain ⟨v,physical,post,fixed⟩ := f.run u hu
  exact ⟨v,physical.congr_text eq,post,fun st => (fixed (Grid.Link.steps (fun p => (eq p).symm) st)).congr eq⟩

theorem FixedPiece.toSource {t P Q} (f : FixedPiece t P Q) : sourceFixed t P := by
  intro u hu
  obtain ⟨v,path,_,fixed⟩ := f.run u hu
  obtain ⟨_,run⟩ := physicalStepsAtCount path
  exact fixed run _ rfl rfl _ (At.self _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
