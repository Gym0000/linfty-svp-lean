import LinftySVP.Layered.Impl.ReduceBasis.MVPopFold
import LinftySVP.Layered.Impl.ReduceBasis.MVParityPath
import LinftySVP.Layered.Impl.ReduceBasis.MVSequence

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

structure Placement {m d} (B : Mat m d) (p pitch tp up vp dst tb : ℕ) : Prop where
  matrix : ∀ i : Fin m, ∀ j : Fin d, p+i.val*pitch+2*j.val+1<dst
  point : tp+2*m≤dst
  left : up+d≤dst
  right : vp+d≤dst
  above : 257<dst
  table : dst+d≤tb

structure Input {m d} (B : Mat m d) (t : Point m) (a v' : Coeff d) (bound : ℚ) (A : Table d)
    (p pitch tp up vp dst tb : ℕ) (mem : Memory) : Prop where
  prices : Prices B t p pitch tp mem
  placement : Placement B p pitch tp up vp dst tb
  leftPtr : mem u.val=(up : ℤ)
  rightPtr : mem v.val=(vp : ℤ)
  dest : mem trial.val=(dst : ℤ)
  tablePtr : mem table.val=(tb : ℤ)
  capacity : mem slots.val=(A.size : ℤ)
  left : CoeffAt mem up a
  right : CoeffAt mem vp v'
  lower : Rational.Pair mem 182 bound
  cells : Slots.At A tb mem

def registers : Finset ℕ := locals 152 ∪ {154,188,189,190,191,192,193,194,216,217}
def scratch (dst d : ℕ) := registers ∪ words dst d

theorem scratch_reg {r : R} {dst d a b} (hi : 257<dst) (safe : r.val∉registers)
    (f : SameOutside (scratch dst d) a b) : b r.val=a r.val :=
  f _ (by have := r.isLt; simp [scratch,words,safe]; omega)

theorem Input.keep {m d B t x y bound A p s tp xp yp dst tb a b}
    (h : @Input m d B t x y bound A p s tp xp yp dst tb a) (f : SameOutside (scratch dst d) a b) :
    Input B t x y bound A p s tp xp yp dst tb b := by
  have hi := h.placement.above
  have bank : registers⊆Face.bankArea := by decide
  have data (i : ℕ) (high : 257 < i) (sep : i<dst ∨ dst+d ≤ i) := f i (by
    have nr : i∉registers := fun x => by have := bank x; simp [Face.bankArea] at this; omega
    simp [scratch,words,nr]; omega)
  have regs (r : R) (q : r.val∉registers) := scratch_reg hi q f
  have pair {i : ℕ} {q : ℚ} (high : 257 < i) (small : i+1<dst) (rp : Rational.Pair a i q) :
      Rational.Pair b i q := ⟨(data _ high (Or.inl (by omega))).trans rp.num,
        (data _ (by omega) (Or.inl small)).trans rp.den⟩
  have mat : BasisAt B p s b := ⟨(regs rows (by decide)).trans h.prices.matrix.height,
    (regs rank (by decide)).trans h.prices.matrix.columns,(regs basis (by decide)).trans h.prices.matrix.first,
    (regs stride (by decide)).trans h.prices.matrix.pitch,h.prices.matrix.above,fun i j =>
      pair (by have := h.prices.matrix.above; omega) (h.placement.matrix i j) (h.prices.matrix.cell i j)⟩
  have pt : PointAt b tp t := by
    rcases h.prices.point with e|⟨ph,pr⟩
    · exact Or.inl e
    · exact Or.inr ⟨ph,fun i => pair (by omega) (by have := h.placement.point; have := i.isLt; omega) (pr i)⟩
  have lc : Literals b := ⟨(regs 44 (by decide)).trans h.prices.literals.1,(regs 45 (by decide)).trans h.prices.literals.2.1,
    (regs 46 (by decide)).trans h.prices.literals.2.2⟩
  have pr : Prices B t p s tp b := ⟨mat,pt,(regs target (by decide)).trans h.prices.ptr,(regs wb (by decide)).trans h.prices.basisWidth,
    (regs wt (by decide)).trans h.prices.pointWidth,lc⟩
  have coeff {ptr : ℕ} {z : Coeff d} (span : ptr+d≤dst) (old : CoeffAt a ptr z) : CoeffAt b ptr z := by
    rcases old with e|⟨ph,val⟩
    · exact Or.inl e
    · exact Or.inr ⟨ph,fun i => (data _ (by omega) (Or.inl (by have := i.isLt; omega))).trans (val i)⟩
  have tab : Slots.At A tb b := by
    refine ⟨h.cells.above,?_⟩
    intro i
    let atI := Slots.atIndex tb d i.val
    have low : tb≤atI := Nat.le_add_right ..
    have after (k : ℕ) := data (atI+k) (by have := h.cells.above; omega) (Or.inr (by have := h.placement.table; omega))
    have head : b atI=a atI := by simpa using after 0
    have e := h.cells.entries i
    cases entry : A[i] with
    | none => rw [entry] at e; exact head.trans e
    | some item =>
      obtain ⟨z,pend⟩ := item
      rw [entry] at e
      exact ⟨head.trans e.1,fun j => (show b (atI+1+j.val)=a (atI+1+j.val) by simpa [Nat.add_assoc] using after (1+j.val)).trans (e.2 j)⟩
  exact ⟨pr,h.placement,(regs u (by decide)).trans h.leftPtr,(regs v (by decide)).trans h.rightPtr,
    (regs trial (by decide)).trans h.dest,(regs table (by decide)).trans h.tablePtr,(regs slots (by decide)).trans h.capacity,
    coeff h.placement.left h.left,coeff h.placement.right h.right,
    ⟨(regs 182 (by decide)).trans h.lower.num,(regs 183 (by decide)).trans h.lower.den⟩,tab⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
