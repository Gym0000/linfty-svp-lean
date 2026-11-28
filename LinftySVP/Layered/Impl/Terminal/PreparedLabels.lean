import LinftySVP.Layered.Impl.Terminal.DirectoryArena
import LinftySVP.Layered.Impl.Terminal.CofactorSetup

/-! All of prepareLabels, including its original determinant and every
cofactor, in one placed execution on the terminal spill page. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit Prime.Prepare MatrixFill
open private Machine.determinant from LinftySVP.Layered.Impl.Terminal.Index

def labelRegs := initialRegs ∪ CofactorPass.regs ∪ CofactorPass.setupRegs ∪ {190,ctl}
def labelWrites (s M n : ℕ) := labelRegs ∪ (Finset.Ico (s+40) (s+44) ∪ Finset.Ico M (CofactorPass.base M n+n))
def prepFuel (n p : ℕ) := 7*(n*n)+7*n+54+30*p.size+1+detFuel n+18+((detFuel n+7)*n+3)

structure Coefficients (a : Input) (d : GridData a.n) (j : Fin a.n) (s M : ℕ) (m : Memory) : Prop where
  pivot : Model.pivot d.gamma.u=some j
  index : m (s+40)=(j.val : ℤ)
  bezout : m (s+41)=Nat.gcdA (d.gamma.u j) d.gamma.p
  scale : m (s+42)=Label.adjustedScale (denominator a.B) (signed a j none)
  determinant : m (s+43)=((integers a.B).det.natAbs : ℤ)
  rows : ∀ i : Fin a.n, m (CofactorPass.base M a.n+i.val) = Label.parity a.n*Label.cofactor (integers a.B) j i

private theorem setup_keep {a w s M j m u} (F : CofactorPass.Fixed a w s M j m) (A : CofactorPass.Arena a w s M)
    (rawEnd : w.ptr+2+2*(a.n*a.n) ≤ s) (h : SameOutside (CofactorPass.setupWrites s) m u) :
    CofactorPass.Fixed a w s M j u := by
  have top := w.above; have lo := A.parent
  have low (i : ℕ) (hi : i ∈ CofactorPass.fixedRegs) : u i=m i := by
    have sm := Finset.mem_range.mp ((by decide : CofactorPass.fixedRegs ⊆ Finset.range 257) hi)
    have reg := Finset.disjoint_left.mp (by decide : Disjoint CofactorPass.fixedRegs CofactorPass.setupRegs) hi
    exact h i (by simp [CofactorPass.setupWrites,reg]; omega)
  have mem (i : ℕ) (hi : 256 < i) (ne : i ≠ s+42) (ne' : i ≠ s+43) := h i (by
    simp [CofactorPass.setupWrites,CofactorPass.setupRegs,show ctl=256 by rfl]; omega)
  refine ⟨?_,(low 0 (by decide)).trans F.parent,
    ⟨(low 240 (by decide)).trans F.rest.zero,(low 241 (by decide)).trans F.rest.one,
     (low 242 (by decide)).trans F.rest.two,(low 243 (by decide)).trans F.rest.three,(low 244 (by decide)).trans F.rest.spill⟩,
    (mem _ (by omega) (by omega) (by omega)).trans F.matrixPtr,(mem _ (by omega) (by omega) (by omega)).trans F.dimension,
    (low 181 (by decide)).trans F.pivot,(low 182 (by decide)).trans F.denominator⟩
  intro i hi
  have len := hi; rw [pairs_length,entries_length] at len
  exact (mem _ (by omega) (by omega) (by omega)).trans (F.raw i hi)

private def leadParts := [Machine.set 180 0,Machine.determinant]
private theorem remaining_text : restParts=leadParts++CofactorPass.setupParts++[CofactorPass.sweep] := rfl

theorem prepare_path {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b m}
    (pg : Page a w d z xs ys b m) (dom : (Request.terminal (a := a) d z xs ys b).domain r)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (width : bits (d.gamma.p : ℤ) ≤ (w.env 0).width) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let M := (Layout.areas s a.n xs.length ys.length).matrices
    Bootstrap.Restored s m →
    ∃ (j : Fin a.n) (u : Memory) (k : ℕ), Steps w Machine.prepareLabels m u k ∧ k ≤ prepFuel a.n d.gamma.p ∧
      SameOutside (labelWrites s M a.n) m u ∧ Coefficients a d j s M u := by
  intro s M rest
  obtain ⟨A,src,_⟩ := arena_bounds dom size
  change CofactorPass.Arena a w s M at A
  change w.ptr+2+2*(a.n*a.n) ≤ s at src
  have slots := A.slots; have lo := A.parent; have rawRoom := A.source; have cap := A.capacity; have above := w.above
  have nle := Nat.le_mul_of_pos_right a.n a.valid.1
  obtain ⟨j,v,k₁,hj,scan,b₁,f,F,coef,jj,bz⟩ := fixed_after_scan pg dom size width rest
  change CofactorPass.Fixed a w s M j v at F
  let v₀ := v.update 180 0
  have zero : Steps w (Machine.set 180 0) v v₀ 1 := by
    simpa [Machine.set,v₀,Named.Op.lower,bank,Op.eval] using Steps.atom (w := w) (m := v) (.const (180 : Fin 256) 0)
      (by intro x h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits 0=0 by rfl]; omega)
  have F₀ : CofactorPass.Fixed a w s M j v₀ := F.keep A (fun i hi => by
    have ne : i≠180 := fun eq => (by decide : 180 ∉ CofactorPass.fixedRegs) (eq ▸ hi)
    simp [v₀,Finsupp.update_apply,ne]) (fun i hi _ => by simp [v₀,Finsupp.update_apply,show i≠180 by omega])
  obtain ⟨v₁,k₂,det,b₂,g,signedWord,abs⟩ := determinant_run j none F₀.raw F₀.parent F₀.rest F₀.matrixPtr F₀.dimension
    (by simp [v₀,selector]) F₀.pivot F₀.denominator (by omega) (by omega) rawRoom (by omega) size.2
  have F₁ := F₀.det_keep A g
  have beforeMat (i : ℕ) (pos : 257 < i) (old : i<M) : v₁ i=v i := by
    exact (g i (by simp [detWrites,CofactorPass.det_high (by omega : 256 < i),Finset.mem_Ico]; omega)).trans
      (by simp [v₀,Finsupp.update_apply,show i≠180 by omega])
  have abs' : v₁ 63=((signed a j none).natAbs : ℤ) := by simpa [signed,Label.parity,Int.natAbs_mul] using abs
  have cf : v₁ (s+39)=(CofactorPass.base M a.n : ℤ) := (beforeMat _ (by omega) (by omega)).trans coef
  obtain ⟨v₂,k₃,setup,b₃,h,detCell,scale,sel,ptr,cnt⟩ := CofactorPass.setup_path F₁.rest signedWord abs'
    F₁.denominator cf F₁.dimension (by omega) (by omega) (by unfold CofactorPass.base; omega) (by omega)
    (signed_width a j none size.2) (integer_widths size.2).1
  obtain ⟨u,k₄,pass,b₄,fr,rows⟩ := CofactorPass.path A (setup_keep F₁ A src h) size.2 sel ptr cnt
  have stay (i : ℕ) (pos : 257 < i) (old : i<M) : u i=v₂ i := fr i (by
    simp [CofactorPass.writes,CofactorPass.reg_high (by omega : 256 < i),Finset.mem_Ico,show ctl=256 by rfl]; omega)
  have keep (i : ℕ) (pos : 257 < i) (ne : i≠s+42) (ne' : i≠s+43) : v₂ i=v₁ i := h i
    (by simp [CofactorPass.setupWrites,CofactorPass.setupRegs,show ctl=256 by rfl]; omega)
  have lead := zero.seq (det.seq (Steps.skip w v₁))
  have rem := Merge.Sequence.append (xs := leadParts++CofactorPass.setupParts) (ys := [CofactorPass.sweep])
    (Merge.Sequence.append (xs := leadParts) (ys := CofactorPass.setupParts) lead setup) (pass.seq (Steps.skip w u))
  have all := Merge.Sequence.append (xs := firstParts) (ys := restParts) scan (remaining_text.symm ▸ rem)
  have zf := (SameOutside.refl ({180}:Finset ℕ) v).update (a := 180) (by simp) (0 : ℤ)
  refine ⟨j,u,_,by rw [prepare_split]; exact all,by unfold prepFuel; omega,
    ((((f.union_trans zf).union_trans g).union_trans h).union_trans fr).mono ?_,hj,?_,?_,?_,?_,rows⟩
  · intro i hi
    change i ∈ (((firstWrites s ∪ {180}) ∪ detWrites M a.n) ∪ CofactorPass.setupWrites s) ∪
      insert 190 (insert ctl (CofactorPass.writes M a.n)) at hi
    by_cases r : i ∈ labelRegs
    · exact Finset.mem_union_left _ r
    have n₁ : i ∉ initialRegs := fun e => r (by simp [labelRegs,e])
    have n₂ : i ∉ CofactorPass.regs := fun e => r (by simp [labelRegs,e])
    have n₃ : i ∉ CofactorPass.setupRegs := fun e => r (by simp [labelRegs,e])
    have n₄ : i ∉ detRegs := fun e => n₂ (by simp [CofactorPass.regs,e])
    have b : i ≠ 180 := fun e => n₂ (by simp [CofactorPass.regs,e])
    have c : i ≠ 190 := fun e => r (by simp [labelRegs,e])
    have d : i ≠ ctl := fun e => r (by simp [labelRegs,e])
    simp [firstWrites,detWrites,CofactorPass.writes,CofactorPass.setupWrites,n₁,n₂,n₃,n₄,b,c,d,Finset.mem_Ico,CofactorPass.base] at hi
    apply Finset.mem_union_right
    simp only [Finset.mem_union,Finset.mem_Ico,CofactorPass.base]; omega
  · exact (stay _ (by omega) (by omega)).trans ((keep _ (by omega) (by omega) (by omega)).trans ((beforeMat _ (by omega) (by omega)).trans jj))
  · exact (stay _ (by omega) (by omega)).trans ((keep _ (by omega) (by omega) (by omega)).trans ((beforeMat _ (by omega) (by omega)).trans bz))
  · exact (stay _ (by omega) (by omega)).trans scale
  · simpa [signed,Label.parity,Int.natAbs_mul,matrix] using (stay (s+43) (by omega) (by omega)).trans detCell

end LinftySVP.Layered.Main.Impl.Terminal.Directory
