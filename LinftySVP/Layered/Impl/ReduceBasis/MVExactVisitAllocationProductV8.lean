import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallHeadersV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel SlideMemory VisitAccess

private def allocSlice : Program := [.const 155 1, .add 155 3 155, .load 152 155, .const 155 1, .add 155 3 155, .load 153 155, .mul 152 152 153, .const 155 50, .add 155 3 155, .store 155 152]
private theorem allocCode : verifyRows (sliceRow 34 allocSlice) 0 program=true := by decide +kernel
attribute [local irreducible] chart program

private def allocReg (fp r pc : ℕ) (u : Memory) : Prop := match pc with
  | 35 => u 155=1
  | 36 => u 155=(fp+1:ℕ)
  | 37 => u 152=r
  | 38 => u 152=r ∧ u 155=1
  | 39 => u 152=r ∧ u 155=(fp+1:ℕ)
  | 40 => u 152=r ∧ u 153=r
  | 41 | 42 | 43 => u 152=(r:ℤ)*r
  | _ => True

theorem allocationProduct {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (rp wp cnt : ℕ) (pos : 0<r) {u : Memory} (pre : Known (SlidePlacedInstall.inputs l a rp wp cnt) u)
    {k z} (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) (atStore : z.pc=43) :
    z.mem 152=(r:ℤ)*r := by
  have start := entry_holds l a rp wp cnt pos pre
  have rank : u (l.fp+1)=r := (scalar_holds ..).mp (((known_append ..).mp pre).1.2.2.1)
  have go := invariant (P := program) (I := allocReg l.fp r) quiet (s := (⟨0,u,false,0,0⟩ : State))
    (by trivial) (fun j v h _ inv o fetch => by
      apply sliceStep allocCode (J := fun pc n => n 3=l.fp ∧ (pc<44 → n (l.fp+1)=r)) _ _ fetch _ inv
      · intro pc n away; change pc≤34 ∨ 44≤pc at away
        unfold allocReg; split <;> first | trivial | omega
      · intro k bound n o hit context before
        change k<10 at bound
        interval_cases k <;> simp [allocSlice] at hit <;> subst o
        all_goals norm_num [allocReg] at before context
        all_goals simp_all [FasterSVP.RAM.Instr.exec,allocReg,Finsupp.update_apply,←Nat.cast_add]
      · exact ⟨(atState l.high start h).2.2,fun earlier =>
          (savedBeforeCopy l.high start h (by omega) (Or.inr (Or.inl rfl))).trans rank⟩) k z reach
  simpa [atStore,allocReg] using go

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
