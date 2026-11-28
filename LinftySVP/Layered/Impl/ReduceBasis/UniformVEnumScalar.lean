import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumPath

/-! Definite assignment for register-only, loop-free pieces of the enumeration
kernels. At a branch only the registers initialized on both exits are exported. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel MV SlideSteps
namespace Scalar

def common {ι : Type*} (S : Finset ℕ) (a : ι → Memory) : Prop :=
  ∀ r ∈ S, ∀ i j, a i r=a j r

def signature : I → Option (ℕ × Finset ℕ)
  | .const d _ => some (d.val,∅)
  | .add d x y | .sub d x y | .mul d x y | .ediv d x y | .emod d x y => some (d.val,{x.val,y.val})
  | _ => none

def check : Text → Finset ℕ → Option (Finset ℕ)
  | .skip,S => some S
  | .atom o,S => do
    let (d,rs) ← signature o
    if rs⊆S then some (insert d S) else none
  | .seq a b,S => do check b (← check a S)
  | .ifPos r a b,S => do
    if r.val∉S then none else return (← check a S) ∩ (← check b S)
  | .whilePos _ _,_ => none

private theorem atom {ι : Type*} (a : ι → Memory) (o : I) (d : ℕ) (rs S : Finset ℕ)
    (sg : signature o=some (d,rs)) (ready : rs⊆S) (old : common S a) :
    let b j := (o.lower bank 0).eval (a j) false
    Path (op o) a b ∧ common (insert d S) b := by
  intro b
  have read (r) (h : r∈rs) := old r (ready h)
  have det : ∀ r, o.lower bank 0 ≠ .fairBit r := by cases o <;> simp_all [signature,Named.Op.lower]
  have agree (i j : ι) : atomBudget (o.lower bank 0).instruction (a i)=atomBudget (o.lower bank 0).instruction (a j) := by
    cases o <;> simp [signature] at sg <;> rcases sg with ⟨rfl,rfl⟩ <;>
      first
      | rfl
      | rename_i dst x y
        have hx := read x.val (by simp) i j
        have hy := read y.val (by simp) i j
        simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hx,hy]
  constructor
  · by_cases h : Nonempty ι
    · obtain ⟨i⟩ := h
      let B := blockBudget [o] (a i)
      refine ⟨B,fun w fit j => ⟨1,Steps.atom o det ?_,(blockBudget_steps [o] _).symm.le⟩⟩
      have eq : B=blockBudget [o] (a j) := by simp [B,blockBudget,agree i j]
      exact (safeOfFit [o] (a j) (by simpa using det) w (eq ▸ fit)).2.1
    · exact ⟨⟨0,0,0⟩,fun _ _ j => (h ⟨j⟩).elim⟩
  · intro r hr i j
    cases o <;> simp [signature] at sg <;> rcases sg with ⟨rfl,rfl⟩
    all_goals
      try
        rename_i dst x y
        have hx := read x.val (by simp) i j
        have hy := read y.val (by simp) i j
    all_goals rcases Finset.mem_insert.mp hr with e|e
    all_goals first
      | solve | subst r; simp [b,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hx,hy]
      | solve | simp [b,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hx,hy,old r e i j]
      | solve | subst r; simp [b,Named.Op.lower,bank,Op.eval]
      | solve | simp [b,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,old r e i j]

theorem run {ι : Type*} (t : Text) {S T : Finset ℕ} (ok : check t S=some T) (a : ι → Memory)
    (h : common S a) : ∃ b, Path t a b ∧ common T b := by
  induction t generalizing S T a with
  | skip =>
    obtain rfl : S=T := Option.some.inj ok
    exact ⟨a,Path.skip a,h⟩
  | atom o =>
    cases e : signature o with
    | none => simp [check,e] at ok
    | some sig =>
      obtain ⟨d,rs⟩ := sig
      by_cases ready : rs⊆S
      · obtain rfl : insert d S=T := by simpa [check,e,ready] using ok
        exact ⟨_,atom a o d rs S e ready h⟩
      · simp [check,e,ready] at ok
  | seq x y ih jh =>
    cases e : check x S with
    | none => simp [check,e] at ok
    | some M =>
      obtain ⟨b,fx,m⟩ := ih e a h
      obtain ⟨c,fy,n⟩ := jh (by simpa [check,e] using ok) b m
      exact ⟨c,fx.seq fy,n⟩
  | ifPos r x y ih jh =>
    by_cases reg : r.val∈S
    swap; · simp [check,reg] at ok
    cases f : check x S with
    | none => simp [check,reg,f] at ok
    | some X =>
      cases g : check y S with
      | none => simp [check,reg,f,g] at ok
      | some Y =>
        obtain rfl : X∩Y=T := by simpa [check,reg,f,g] using ok
        by_cases ne : Nonempty ι
        swap; · exact ⟨a,⟨⟨0,0,0⟩,fun _ _ j => (ne ⟨j⟩).elim⟩,fun _ _ j => (ne ⟨j⟩).elim⟩
        obtain ⟨i⟩ := ne
        let z := a i r.val
        by_cases on : 0<z
        · obtain ⟨b,⟨B,go⟩,out⟩ := ih f a h
          refine ⟨b,⟨(Physical.control 1 z).join B,fun w hw j => ?_⟩,fun k hk => out k (Finset.mem_inter.mp hk).1⟩
          obtain ⟨fit,rest⟩ := Budget.fits_join.mp hw
          obtain ⟨k,st,hk⟩ := go w rest j
          have eq := h _ reg j i
          exact ⟨_,Steps.ifTrue (eq ▸ on) fit.1 (eq ▸ fit.2) st,Nat.add_le_add_left hk 1⟩
        · obtain ⟨b,⟨B,go⟩,out⟩ := jh g a h
          refine ⟨fun j => (b j).update ctl 1,⟨(Physical.control 3 z).join B,fun w hw j => ?_⟩,?_⟩
          · obtain ⟨fit,rest⟩ := Budget.fits_join.mp hw
            obtain ⟨k,st,hk⟩ := go w rest j
            have eq := h _ reg j i
            refine ⟨_,Steps.ifFalse (eq ▸ on) fit.1 (eq ▸ fit.2) st,?_⟩
            change 1+k+2≤3+B.steps
            omega
          · intro k hk l j
            simp [Finsupp.update_apply,out k (Finset.mem_inter.mp hk).2 l j]
  | whilePos => simp [check] at ok

end Scalar
end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
