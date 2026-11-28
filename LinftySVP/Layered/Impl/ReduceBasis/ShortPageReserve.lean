import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLayout
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueries

/-! A concrete size target for a provider used inside the outer shortVia
frame. The caller's history and the child's reservation share one page. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 C5.Widths

theorem nested_room_degree (n S fp p cells e : ℕ) (degree : e+1 ≤ 2048)
    (offset : p ≤ fp+(n+S+2)^e) (storage : cells ≤ 3^n*(n+S+2)^e) :
    p+cells ≤ fp+page n S := by
  let x := n+S+2
  have twice : 2*x^e ≤ x^(e+1) := by
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (x^e) (by (dsimp [x]; omega))
  have allow : 3^n*(2*x^e) ≤ page n S :=
    (Nat.mul_le_mul_left (3^n) (twice.trans (Nat.pow_le_pow_right (by omega) degree))).trans
      (Nat.mul_le_mul_left (3^n) (Nat.le_add_left _ _))
  have sum : x^e+3^n*x^e ≤ page n S := by
    calc
      _ ≤ 3^n*x^e+3^n*x^e := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
      _ = 3^n*(2*x^e) := by rw [two_mul,Nat.mul_add]
      _ ≤ _ := allow
  change p ≤ fp+x^e at offset
  change cells ≤ 3^n*x^e at storage
  omega

theorem nested_room (n S fp p cells : ℕ)
    (offset : p ≤ fp+(n+S+2)^1900)
    (storage : cells ≤ 3^n*(n+S+2)^1900) : p+cells ≤ fp+page n S :=
  nested_room_degree n S fp p cells 1900 (by decide) offset storage

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
