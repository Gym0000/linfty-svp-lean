import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFragment
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumScalar

/-! Exact reference budgets for straight scalar code, including tests. The
definite-assignment check permits arbitrary values outside the entry words. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel MV SlideSteps
open UniformVEnum.Scalar (check signature)

def Agree (S : Finset ℕ) (ref u : Memory) : Prop := ∀ r ∈ S, u r = ref r

/-- `check` excludes loops and indirect memory. Unselected branches incur
no steps. A false test includes the compiler transfer to register 256. -/
noncomputable def scalarTrace : Text → Memory → Memory × Budget
  | .skip,m => (m,⟨0,0,0⟩)
  | .atom o,m => ((o.lower bank 0).eval m false,atomBudget (o.lower bank 0).instruction m)
  | .seq t s,m =>
    let (a,A) := scalarTrace t m
    let (b,B) := scalarTrace s a
    (b,A.join B)
  | .ifPos r t s,m =>
    if 0 < m r.val then
      let (v,B) := scalarTrace t m
      (v,(Physical.control 1 (m r.val)).join B)
    else
      let (v,B) := scalarTrace s m
      (v.update ctl 1,(Physical.control 3 (m r.val)).join B)
  | .whilePos _ _,m => (m,⟨0,0,0⟩)

private theorem scalarAtom {S : Finset ℕ} (o : I) (ref : Memory) (dest : ℕ) (src : Finset ℕ)
    (sig : signature o = some (dest,src)) (ready : src ⊆ S) :
    FragmentIn (op o) {dest} (Agree S ref)
      (Agree (insert dest S) ((o.lower bank 0).eval ref false)) (atomBudget (o.lower bank 0).instruction ref) := by
  intro w fit u old
  have rd (j) (inSrc : j ∈ src) := old j (ready inSrc)
  have det : ∀ d, o.lower bank 0 ≠ .fairBit d := by cases o <;> simp_all [signature,Named.Op.lower]
  have same : atomBudget (o.lower bank 0).instruction u = atomBudget (o.lower bank 0).instruction ref := by
    cases o <;> simp [signature] at sig <;> rcases sig with ⟨rfl,rfl⟩ <;> first | rfl |
      (rename_i d x y
       simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
         rd x.val (by simp),rd y.val (by simp)])
  have safe := (safeOfFit [o] u (by simpa using det) w (by
    simpa [blockBudget,Budget.join,Budget.fits,same] using fit)).2.1
  refine ⟨_,1,Steps.atom o det safe,le_rfl,?_,?_⟩
  · cases o <;> simp [signature] at sig <;> rcases sig with ⟨rfl,rfl⟩ <;>
      simp [Named.Op.lower,bank,Op.eval] <;>
      exact (SameOutside.refl _ _).update (Finset.mem_singleton_self _) _
  · intro r hr
    cases o <;> simp [signature] at sig <;> rcases sig with ⟨rfl,rfl⟩
    all_goals try
      rename_i dst x y
      have hy := rd y.val (by simp)
    all_goals rcases Finset.mem_insert.mp hr with h|h
    all_goals first
      | solve | subst r; simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply, *]
      | solve | simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,old r h, *]

private theorem check_seq {a b : Text} {S U : Finset ℕ} (ok : check (.seq a b) S=some U) :
    ∃ A, check a S=some A ∧ check b A=some U := by
  exact Option.bind_eq_some_iff.mp (show (check a S).bind (check b) = some U from ok)

private theorem check_ifPos {r : R} {a b : Text} {S U : Finset ℕ} (ok : check (.ifPos r a b) S=some U) :
    r.val∈S ∧ ∃ A, check a S=some A ∧ ∃ B, check b S=some B ∧ A∩B=U := by
  by_cases mem : r.val∈S
  · exact ⟨mem,by simpa [check,mem,Option.bind_eq_some_iff] using ok⟩
  · simp [check,mem] at ok

/-- The explicit budget is calculated on the reference alone. -/
theorem scalarIn (t : Text) (ref : Memory) {S U : Finset ℕ} (ok : check t S = some U) :
    FragmentIn t (Finset.range 257) (Agree S ref) (Agree U (scalarTrace t ref).1) (scalarTrace t ref).2 := by
  induction t generalizing S U ref with
  | skip =>
    obtain rfl : S = U := Option.some.inj ok
    exact FragmentIn.skip _ _
  | atom o =>
    cases sig : signature o with
    | none => simp [check,sig] at ok
    | some pair =>
      obtain ⟨d,rs⟩ := pair
      by_cases ready : rs ⊆ S
      · obtain rfl : insert d S = U := by simpa [check,sig,ready] using ok
        apply (scalarAtom o ref d rs sig ready).retain _ (fun _ _ _ _ h => h)
        apply Finset.singleton_subset_iff.mpr
        cases o <;> simp [signature] at sig <;> rcases sig with ⟨rfl,rfl⟩ <;>
          exact Finset.mem_range.mpr ((Fin.isLt _).trans (by decide : 256 < 257))
      · simp [check,sig,ready] at ok
  | seq a b ih jh =>
    obtain ⟨_,eq,next⟩ := check_seq ok
    exact (ih ref eq).seq (jh _ next)
  | ifPos r a b ih jh =>
    obtain ⟨mem,_,ca,_,cb,rfl⟩ := check_ifPos ok
    by_cases pos : 0 < ref r.val
    · rw [scalarTrace,ite_eq_left pos]
      apply FragmentIn.yes pos (fun _ h => h _ mem)
      exact (ih ref ca).weaken (fun _ => id) (fun _ h j hj => h j (Finset.mem_inter.mp hj).1)
    · rw [scalarTrace,ite_eq_right pos]
      intro w fit u hu
      obtain ⟨hw,hb⟩ := Budget.fits_join.mp fit
      obtain ⟨v,k,path,fee,fr,out⟩ := jh ref cb w hb u hu
      have eq := hu _ mem
      refine ⟨_,_,Steps.ifFalse (eq ▸ pos) hw.1 (eq ▸ hw.2) path,by change 1+k+2 ≤ 3+_; omega,
        fr.update (by decide : ctl ∈ Finset.range 257) 1,?_⟩
      intro j hj
      simp [Finsupp.update_apply,out j (Finset.mem_inter.mp hj).2]
  | whilePos => simp [check] at ok

/-- Direct-register scalar traces always fit the controller and register bank. -/
theorem scalar_top (t : Text) (ref : Memory) {S U : Finset ℕ} (ok : check t S = some U) :
    (scalarTrace t ref).2.top ≤ 257 := by
  induction t generalizing ref S U with
  | skip => exact Nat.zero_le _
  | atom o =>
    cases o <;> first
      | solve | simp [check,signature] at ok
      | solve |
        simp only [scalarTrace,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,
          List.toFinset_cons,List.toFinset_nil,Finset.sup_insert,Finset.sup_empty,Finset.sup_singleton,
          max_le_iff] <;>
        simp (disch := omega) [Named.Allocation.fin, Named.Allocation.address] <;> omega
  | seq a b ih jh =>
    obtain ⟨_,ca,cb⟩ := check_seq ok
    exact max_le (ih ref ca) (jh _ cb)
  | ifPos r a b ih jh =>
    obtain ⟨_,_,ca,_,cb,_⟩ := check_ifPos ok
    by_cases on : 0 < ref r.val
    · simpa only [scalarTrace,ite_eq_left on,Budget.join,Physical.control] using max_le (le_refl 257) (ih ref ca)
    · simpa only [scalarTrace,ite_eq_right on,Budget.join,Physical.control] using max_le (le_refl 257) (jh ref cb)
  | whilePos => simp [check] at ok

/-- Replay from any register agreement in a window with the published
operand width. The returned memory is the one from the physical rule. -/
theorem scalar_rule (t : Text) (ref : Memory) {S U : Finset ℕ} {D : Finset ℕ} {P Q : Memory → Prop}
    (ok : check t S = some U) (start : ∀ u, P u → Agree S ref u) (spec : SlideMemory.PhysicalRule t D P Q) :
    FragmentIn t D P Q ⟨(scalarTrace t ref).2.steps,257,(scalarTrace t ref).2.width⟩ := by
  have f := ((scalarIn t ref ok).weaken start (fun _ _ => True.intro)).both spec
  exact (f.weaken (fun _ => id) (fun _ h => h.2)).widen le_rfl (scalar_top t ref ok) le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
