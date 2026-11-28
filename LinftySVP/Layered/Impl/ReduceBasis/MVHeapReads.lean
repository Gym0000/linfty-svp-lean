import LinftySVP.Layered.Impl.ReduceBasis.MVCVPSweep
import LinftySVP.Layered.Impl.ReduceBasis.MVPopLocated

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem Face.Input.before {m d B t V p s tp vp zp xp a b R H} (h : @Face.Input m d B t V p s tp vp a)
    (lay : Walk.Arrangement B V p s tp vp zp xp) (fr : SameOutside (R∪H) a b) (bank : R⊆Face.bankArea)
    (regs : ∀ i∈CVP.priceHeaders,i∉R) (high : ∀ i∈H,zp ≤ i) : Face.Input B t V p s tp vp b :=
  lay.keepInput h fr bank regs high

theorem CoeffAt.untouched {a b p D d} {z : Coeff d} (h : CoeffAt a p z) (fr : SameOutside D a b)
    (safe : ∀ i : Fin d, p+i.val∉D) : CoeffAt b p z := by
  rcases h with e|⟨hp,q⟩
  · exact Or.inl e
  · exact Or.inr ⟨hp,fun i => (fr _ (safe i)).trans (q i)⟩

theorem Slots.member {d n} (base : ℕ) (i : Fin n) {k : ℕ} (bound : k≤d) :
    Slots.atIndex base d i.val+k∈words base (n*(d+1)) := by
  have lim := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at lim
  simp [words,Slots.atIndex]; omega

theorem Slots.At.untouched {d A p a b D} (h : @Slots.At d A p a) (fr : SameOutside D a b)
    (safe : ∀ i∈words p (A.size*(d+1)),i∉D) : Slots.At A p b := by
  refine ⟨h.above,?_⟩
  intro i
  have keep (k : ℕ) (hk : k≤d) := fr _ (safe _ (Slots.member p i hk))
  have head : b (Slots.atIndex p d i.val)=a (Slots.atIndex p d i.val) := by simpa using keep 0 (Nat.zero_le d)
  have old := h.entries i
  cases e : A[i] with
  | none => rw [e] at old; exact head.trans old
  | some x =>
    obtain ⟨z,tag⟩ := x
    rw [e] at old
    refine ⟨head.trans old.1,?_⟩; intro j
    have c := keep (1+j.val) (by have := j.isLt; omega)
    exact (show b (Slots.atIndex p d i.val+1+j.val)=a _ by simpa [Nat.add_assoc] using c).trans (old.2 j)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
