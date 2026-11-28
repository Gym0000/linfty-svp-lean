import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFragment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option linter.unusedSimpArgs false

theorem runWithSpec {t D P Q b} (spec : SlideMemory.PhysicalRule t D P Q)
    (runs : ∀ w, b.fits w → ∀ u, P u → ∃ v k, Steps w t u v k ∧ k ≤ b.steps) :
    FragmentIn t D P Q b := by
  intro w fit u hu
  obtain ⟨v,k,st,fee⟩ := runs w fit u hu
  obtain ⟨v',ref,fr,out⟩ := spec u hu
  obtain rfl : v=v' := ref.memory st
  exact ⟨v,k,st,fee,fr,out⟩

theorem flatWithSpec (os : Ops) {D P Q T X} (spec : SlideMemory.PhysicalRule (Layered.block os) D P Q)
    (safe : ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → safeBlock w os u) :
    FragmentIn (Layered.block os) D P Q ⟨os.length,T,X⟩ :=
  runWithSpec spec (fun w fit u h => ⟨_,_,Steps.block _ (safe w fit.1 fit.2 u h),le_rfl⟩)

theorem constantsSteps {w : Window} (v : Memory) (cap : 257≤w.hi) (wide : 2≤(w.env 0).width) :
    ∃ u, Steps w MV.constants v u 3 := by
  let ops : Ops := [.const zero 0,.const one 1,.const two 2]
  have oneW : bits (1:ℤ)≤(w.env 0).width := (by decide : 1≤2).trans wide
  exact ⟨_,Steps.block ops (by
    simp [ops,zero,one,two,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      oneW,show bits (2:ℤ)≤_ from wide,show bits (0:ℤ)≤_ from Nat.zero_le _] <;> omega)⟩

/-- The two indirect loads and every intermediate address of a strided
matrix cell. An unused stride can exceed the arena and is priced as a word. -/
theorem basisCellIn (dst i j : R) (p s x y T X : ℕ) (q : ℚ)
    (dh : 49 < dst.val) (dn : (dst+1).val=dst.val+1) (jh : 49<j.val) (hp : 257<p)
    (endAt : p+x*s+2*y+2 ≤ T) (addrW : T.size ≤ X)
    (xW : x.size ≤ X) (sW : s.size ≤ X) (qW : Rational.Width q X) :
    FragmentIn (basisCell dst i j) (pairWrites dst)
      (fun a => a basis.val=(p : ℤ) ∧ a stride.val=(s : ℤ) ∧ a i.val=(x : ℤ) ∧ a j.val=(y : ℤ) ∧
        a 45=1 ∧ Rational.Pair a (p+x*s+2*y) q) (fun a => Rational.Pair a dst.val q) ⟨7,T,X⟩ := by
  apply flatWithSpec _ (fun a h => basisCell_path dst i j a p s x y q dh dn jh hp
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  rintro w room wide a ⟨bp,st,ix,jy,oneA,stored⟩
  change a 164=_ at bp
  change a 162=_ at st
  have indexW (k : ℕ) (hk : k ≤ T) : addressBits k ≤ (w.env 0).width := (Nat.size_le_size hk).trans (addrW.trans wide)
  obtain ⟨j48,ne1,ne2,ne3⟩ : j.val ≠ 48 ∧ dst.val ≠ 49 ∧ dst.val ≠ 48 ∧ dst.val ≠ 45 := by omega
  have ep : ((p : ℤ)+x*s+(y+y)).toNat=p+x*s+2*y := by omega
  have ep' : ((p : ℤ)+x*s+(y+y)+1).toNat=p+x*s+2*y+1 := by omega
  have den : addressBits q.den ≤ (w.env 0).width := qW.den.trans wide
  obtain ⟨a1,a2,a3,a5⟩ : p+x*s+2*y≠48 ∧ p+x*s+2*y≠49 ∧ p+x*s+2*y+1≠48 ∧ p+x*s+2*y+1≠dst.val := by omega
  simp [qread,addr,aux,basis,stride,one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    memoryAddresses,operands,Finsupp.update_apply,dn,j48,bp,st,ix,jy,oneA,ep,ep',stored.num,stored.den,
    a1,a2,a3,(by omega),a5,ne1,ne2,ne3,ne1.symm,ne2.symm,ne3.symm,
    (qW.num.trans wide),den,show addressBits x ≤ _ from xW.trans wide,show addressBits s ≤ _ from sW.trans wide]
  all_goals repeat' apply And.intro
  all_goals try simp only [← Int.natCast_mul, ← Int.natCast_add]
  all_goals first | exact indexW _ (by omega) | omega

/-- Rational fetch on a non-null array. -/
theorem getQIn (dst base i : R) (p j T X : ℕ) (q : ℚ) (dn : (dst+1).val=dst.val+1)
    (dh : 49 < dst.val) (bh : 49 < base.val) (hp : 257 < p)
    (endAt : p+2*j+2 ≤ T) (addrW : T.size ≤ X) (qW : Rational.Width q X) :
    FragmentIn (getQ dst base i) (pairWrites dst)
      (fun a => a base.val=(p : ℤ) ∧ a i.val=(j : ℤ) ∧ a 45=1 ∧ Rational.Pair a (p+2*j) q)
      (fun a => Rational.Pair a dst.val q) ⟨6,T,X⟩ := by
  apply runWithSpec (fun a h => getQ_path dst base i a p j q dh dn (by omega) h.1 h.2.1 h.2.2.1 (Or.inr ⟨hp,h.2.2.2⟩))
  rintro w fit a ⟨bp,ix,oneA,stored⟩
  have room : T ≤ w.hi := fit.1
  have wide : X ≤ (w.env 0).width := fit.2
  have readW (k : ℕ) (hk : k ≤ T) : bits (k : ℤ) ≤ (w.env 0).width := (Nat.size_le_size hk).trans (addrW.trans wide)
  let os := [.add aux i i,.add aux base aux] ++ qread dst aux
  have ep : ((p : ℤ)+(j+j)).toNat=p+2*j := by omega
  have ep' : ((p : ℤ)+(j+j)+1).toNat=p+2*j+1 := by omega
  have num := qW.num.trans wide
  have den : addressBits q.den ≤ (w.env 0).width := qW.den.trans wide
  have safe : safeBlock w os a := by
    simp (disch := omega) [ite_eq_right,os,qread,addr,aux,one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,dn,bp,ix,oneA,ep,ep',stored.num,stored.den,num,den]
    all_goals repeat' apply And.intro
    all_goals try simp only [← Int.natCast_mul, ← Int.natCast_add]
    all_goals first
      | exact readW _ (by omega)
      | exact readW 1 (by omega)
      | exact (show bits (((p+(j+j) : ℕ) : ℤ)+1) ≤ _ from by
          simpa only [Nat.cast_add,Nat.cast_one] using readW (p+(j+j)+1) (by omega))
      | omega
  exact ⟨_,_,Steps.ifTrue (by change 0<a base.val; rw [bp]; omega) (by change 256 < w.hi; omega)
    (bp ▸ readW p (by omega)) (Steps.block os safe),le_rfl⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
