import LinftySVP.Layered.Impl.ReduceBasis.MVCVP
import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Dyadic
open Algorithm Structured Kit C5 ArrayKernel

theorem left_unit {α β : Type} (x : α) (f : α → Run β) : ((pure x : Run α) >>= f)=f x := by
  cases h : f x with
  | mk a b c d => simp [Bind.bind,Pure.pure,paid,h]

theorem right_unit {α : Type} (x : Run α) : (x >>= pure)=x := by
  cases x; simp [Bind.bind,Pure.pure,paid]

theorem assoc {α β γ : Type} (x : Run α) (f : α → Run β) (g : β → Run γ) :
    ((x >>= f) >>= g)=(x >>= fun a => f a >>= g) := by
  simp [Bind.bind,List.append_assoc,Nat.add_assoc,max_assoc]

def descend {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    ℕ → ℕ → Coeff d → Run (Coeff d)
  | 0,_,z => pure z
  | n+1,s,z => C5.walk B V t s (2^d) z >>= fun y => descend B V t n (s/2) y

/-- The immediate scale is halved after every physical walk. A positive
level count ends with one, including when the initial face ratio is zero. -/
theorem descend_eq {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (k : ℕ) (z : Coeff d) :
    descend B V t (k+1) (2^k) z =
      ((List.range (k+1)).reverse.foldlM (fun v i => C5.walk B V t (2^i) (2^d) v) z) := by
  induction k generalizing z with
  | zero => simp [descend,List.range_succ,List.foldlM_cons,List.foldlM_nil]
  | succ k ih =>
    rw [List.range_succ,List.reverse_append]
    simp only [List.reverse_singleton,List.singleton_append,List.foldlM_cons]
    unfold descend
    rw [show 2^(k+1)/2=2^k by rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]]
    simp only [ih]

def fromTarget {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) := do
  let (a,_) ← C5.face B t V
  let k := (⌈a⌉₊).size
  descend B V t (k+1) (2^k) 0

theorem fromTarget_eq {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    fromTarget B V t=C5.cvp B V t := by
  simp only [fromTarget,C5.cvp,descend_eq]

theorem ceil_word (a : ℚ) : (-((-a.num)/(a.den : ℤ))).toNat=⌈a⌉₊ := by
  rw [← Int.ceil_toNat,Rat.ceil_def' ]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Dyadic
