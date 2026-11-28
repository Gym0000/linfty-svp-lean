import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallNativeV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (number)

private def installDirect : Instr → Prop
  | .load d _ | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ =>
      number d∈Face.bankArea
  | .store .. | .jmpPos .. => True
  | .randBit .. | .halt => False

private instance (i : Instr) : Decidable (installDirect i) := by cases i <;> unfold installDirect <;> infer_instance

private theorem installDirectCheck :
    (fragment ctl (lowered SlideProgram.install) 0).all (fun i => decide (installDirect i))=true := by decide +kernel

/-- The static destinations of every compiled instruction of the install
occur inside the renamed bank. The only data-dependent cases left below
are the effective heap accesses and the words charged on those and jumps. -/
theorem visitInstallDirectWrites {pc : ℕ} {i : Instr}
    (fetch : (fragment ctl (lowered SlideProgram.install) 0)[pc]?=some i) : installDirect i := by
  exact of_decide_eq_true ((List.all_eq_true.mp installDirectCheck) _ (List.mem_of_getElem? fetch))

def visitInstallDynamic (E : Finset ℕ) (width : ℕ) (u : Memory) : Instr → Prop
  | .load _ p => number (u p).toNat=(u p).toNat ∧ bits (u (u p).toNat)≤width
  | .store p a => number (u p).toNat=(u p).toNat ∧ (u p).toNat∈E ∧ bits (u a)≤width
  | .jmpPos r _ => bits (u r)≤width
  | _ => True

def VisitInstallDynamicAccess {m d} (w : Window) (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d) :=
  let l := visitInstallLayout p B hp hj
  let a := visitInstallArgs B j
  let next := visitLayouts B (p+2*m*d) (j+1)
  ∀ u, Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount) u →
    AtSteps (fragment ctl (lowered SlideProgram.install) 0) (Executed.count SlideProgram.install u)
      (⟨0,u,false,0,0⟩ : State) (visitInstallDynamic (visitLentArea l) (w.env 0).width)

theorem visitInstallAccess_of_dynamic {m d} (w : Window) (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    (dynamic : VisitInstallDynamicAccess w p B hp hj) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    ShortBank.Accesses w (visitLentArea l) SlideProgram.install (Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount)) := by
  intro l a next u input k before state reached live i fetch
  have static := visitInstallDirectWrites fetch
  have data := dynamic u input k before state reached live i fetch
  have sub : Face.bankArea⊆visitLentArea l :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  cases i <;> simp only [installDirect,visitInstallDynamic,ShortBank.extraAccess] at static data ⊢
  all_goals first | contradiction | exact data | exact sub static | exact ⟨data.1,sub static,data.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
