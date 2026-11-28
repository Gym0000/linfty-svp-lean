import LinftySVP.Layered.Impl.ReduceBasis.ArrayLayout

/-! Two proofs of execution of the same returning fragment, even with
different pricing windows, return the same memory. This permits a separate
frame experiment at a larger proof-only window without charging that
experiment to the production run. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

private theorem after_halt {prog : Program} {s u : State} {k n : ℕ}
    (run : Algorithm.run prog k s=PMF.pure u) (live : u.halted=false)
    (stop : prog[u.pc]?=some .halt) (lt : k<n) :
    Algorithm.run prog n s=PMF.pure (u.advance 1 u.pc u.mem true) := by
  rw [show n=k+((n-k-1)+1) by omega,run_add,run,PMF.pure_bind]
  change (step prog u).bind (Algorithm.run prog (n-k-1))=_
  rw [step_halt _ _ live stop,PMF.pure_bind,run_halted _ _ _ rfl]

theorem uniqueMemory {a b : Window} {t m u v k j} (x : Steps a t m u k) (y : Steps b t m v j) :
    u=v := by
  let s : State := ⟨0,m,false,0,0⟩
  let f := fragment ctl (lowered t) 0
  let prog := f++[.halt]
  have placed : At prog 0 f := (At.self prog).left
  have endPc : prog[(lowered t).size]?=some .halt := by
    rw [show (lowered t).size=f.length from (fragment_length ..).symm]
    simp [prog]
  obtain ⟨a',am,ap,al,ar⟩ := x s rfl
  obtain ⟨b',bm,bp,bl,br⟩ := y s rfl
  have ra := (ar prog rfl placed _ le_rfl).run
  have rb := (br prog rfl placed _ le_rfl).run
  have ea := after_halt (n := max k j+1) ra (al rfl) ((by simpa [s] using ap) ▸ endPc) (by omega)
  have eb := after_halt (n := max k j+1) rb (bl rfl) ((by simpa [s] using bp) ▸ endPc) (by omega)
  have inj {a b : State} (e : PMF.pure a=PMF.pure b) : a=b := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [← e]; simp
  exact am.symm.trans ((congrArg (fun z : State => z.mem) (inj (ea.symm.trans eb))).trans bm)

def Budget.window (b : Budget) : Window := ⟨258,b.top,b.width,by decide⟩
theorem Budget.fits_window (b : Budget) : b.fits b.window :=
  ⟨le_rfl,by simp [Budget.window,Window.env]; omega⟩

/-- A slice may contain externally owned data. Only physically used fields
override it. All other public words can be carried across an invocation. -/
theorem background_entry {K} (l : Layout K) (h : Headers) (a : Grid K) (m : Memory)
    (input : Represents ({l with background := fun _ => none}.store h a) m) :
    Represents ({l with background := fun i => some (m i)}.store h a) m := by
  classical
  intro i z hz
  let orig := {l with background := fun _ => none}
  let aug := {l with background := fun i => some (m i)}
  have po (f : Field K) : orig.physical f=l.physical f := by cases f <;> rfl
  have pa (f : Field K) : aug.physical f=l.physical f := by cases f <;> rfl
  change aug.store h a i=some z at hz
  by_cases ex : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := ex
    apply input
    change orig.store h a (l.physical f)=some z
    rw [← po f,orig.get]
    rw [← pa f,aug.get] at hz; exact hz
  · have no : ¬∃ f, aug.physical f=i := by simpa only [pa] using ex
    by_cases ht : i∈temps <;> simp_all [Layout.store,no,finish,aug]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
