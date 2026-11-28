import LinftySVP.Layered.Impl.ReduceBasis.MVSeed
import LinftySVP.Layered.Impl.ReduceBasis.MVPop
import LinftySVP.Layered.Impl.ReduceBasis.MVScorePath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

structure Prices {m d} (B : Mat m d) (t : Point m) (p s tp : ℕ) (v : Memory) : Prop where
  matrix : BasisAt B p s v
  point : PointAt v tp t
  ptr : v target.val=(tp : ℤ)
  basisWidth : v wb.val=(width B : ℤ)
  pointWidth : v wt.val=(pwidth t : ℤ)
  literals : Literals v

def priceReads : Finset ℕ := {44,45,46,152,153,160,161,162,164,165}

theorem Prices.keep {m d B t p s tp a b D} (src : @Prices m d B t p s tp a) (f : SameOutside D a b)
    (bank : D⊆Face.bankArea) (live : ∀ i∈priceReads, i∉D) : Prices B t p s tp b := by
  have high (i : ℕ) (h : 257 < i) := f i (fun x => by have := bank x; simp [Face.bankArea] at this; omega)
  have pair {q : ℚ} {i : ℕ} (h : 257 < i) (v : Rational.Pair a i q) : Rational.Pair b i q :=
    ⟨(high _ h).trans v.num,(high _ (by omega)).trans v.den⟩
  have hp := src.matrix.above
  have B' : BasisAt B p s b := ⟨(f _ (live _ (by decide))).trans src.matrix.height,
    (f _ (live _ (by decide))).trans src.matrix.columns,(f _ (live _ (by decide))).trans src.matrix.first,
    (f _ (live _ (by decide))).trans src.matrix.pitch,hp,fun i j => pair (by omega) (src.matrix.cell i j)⟩
  refine ⟨B',?_,(f _ (live _ (by decide))).trans src.ptr,(f _ (live _ (by decide))).trans src.basisWidth,
    (f _ (live _ (by decide))).trans src.pointWidth,(f _ (live _ (by decide))).trans src.literals.1,
    (f _ (live _ (by decide))).trans src.literals.2.1,(f _ (live _ (by decide))).trans src.literals.2.2⟩
  rcases src.point with h|⟨tp,e⟩
  · exact Or.inl h
  · exact Or.inr ⟨tp,fun i => pair (by omega) (e i)⟩

namespace Slots

def atIndex (p d i : ℕ) := p+i*(d+1)
def State {d} (v : Memory) (p : ℕ) : Option (Coeff d × Bool) → Prop
  | none => v p=0
  | some (z,b) => v p=(if b then 2 else 1) ∧ ∀ j : Fin d, v (p+1+j.val)=z j

structure At {d} (A : Table d) (p : ℕ) (v : Memory) : Prop where
  above : 257<p
  entries : ∀ i : Fin A.size, State v (atIndex p d i.val) A[i]

theorem At.keep {d A p a b D} (h : @At d A p a) (f : SameOutside D a b) (bank : D⊆Face.bankArea) :
    At A p b := by
  have high (j : ℕ) (hj : p≤j) := f j (fun x => by have bankHit := bank x; have := h.above; simp [Face.bankArea] at bankHit; omega)
  refine ⟨h.above,?_⟩
  intro i
  have low : p≤atIndex p d i.val := Nat.le_add_right ..
  have old := h.entries i
  cases eq : A[i] with
  | none => rw [eq] at old; exact (high _ low).trans old
  | some data =>
    obtain ⟨z,b⟩ := data
    rw [eq] at old
    exact ⟨(high _ low).trans old.1,fun j => (high _ (by omega)).trans (old.2 j)⟩

theorem entry_path (p d i : ℕ) (v : Memory) (dest idx : R) (high : idx.val≠48)
    (tb : v table.val=(p : ℤ)) (rk : v rank.val=(d : ℤ))
    (iv : v idx.val=(i : ℤ)) (oneV : v 45=1) :
    ∃ u, Physical (entry dest idx) v u ∧ SameOutside {48,dest.val} v u ∧ u dest.val=(atIndex p d i : ℤ) := by
  let os : Ops := [.add addr rank one,.mul addr idx addr,.add dest table addr]
  have go := Physical.blockRun os v (by simp [os,Named.Op.lower])
  have f := evalBlock_frame (d := ({48,dest.val} : Finset ℕ)) (ops := os) (m := v) (by
    simp [os,addr,writesIn,Named.Op.lower,bank,Op.writeAddress])
  change v 186=(p : ℤ) at tb
  change v 161=(d : ℤ) at rk
  exact ⟨_,go,f,by simp [os,atIndex,table,addr,rank,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    tb,rk,iv,high,oneV]⟩

end Slots
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
