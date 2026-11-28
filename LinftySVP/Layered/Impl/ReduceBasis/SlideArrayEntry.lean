import LinftySVP.Layered.Impl.ReduceBasis.SlideTidy
import LinftySVP.Layered.Impl.ReduceBasis.SlideDual
import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArray
open Algorithm Structured Kit ArrayKernel C5

theorem entry {K} (l : Layout K) (h : Headers) (a : Grid K) (u : Memory)
    (head : ∀ i z, h i=some z → u i.reg.val=z)
    (cells : ∀ k q, a k=some q → Rational.Pair u (l.addr k) q) :
    Represents ((l.withBG (fun _ => none)).store h a) u := by
  let e := l.withBG (fun _ => none)
  intro i z hx
  by_cases hit : ∃ f, e.physical f=i
  · obtain ⟨f,rfl⟩ := hit
    change e.store h a _=some z at hx
    rw [e.get] at hx
    cases f with
    | port b => exact head b z hx
    | num k =>
      cases v : a k with
      | none => simp [fieldValue,v] at hx
      | some q => exact (cells k q v).num.trans (by simpa [fieldValue,v] using hx)
    | den k =>
      cases v : a k with
      | none => simp [fieldValue,v] at hx
      | some q => exact (cells k q v).den.trans (by simpa [fieldValue,v] using hx)
  · change e.store h a i=some z at hx
    rw [e.hole h a i hit] at hx
    simp [e,Layout.withBG,finish] at hx

def Basis {m d} (u : Memory) (p : ℕ) (B : Mat m d) :=
  ∀ i j, Rational.Pair u (p+2*(i.val*d+j.val)) (B i j)

theorem heads {p m d : ℕ} (u : Memory) (rows : u 160=(m : ℤ)) (rank : u 161=(d : ℤ)) (base : u 164=(p : ℤ)) :
    ∀ i z, LLL.basicHeaders p m d i=some z → u i.reg.val=z := by
  intro i z hz
  fin_cases i <;> simp [LLL.basicHeaders] at hz <;> subst z
  · exact rows
  · exact rank
  · exact base

theorem tidy {p m d : ℕ} (hp : 257<p) (B : Mat m d) (U : Change d) (u : Memory)
    (h₀ : u 160=(m : ℤ)) (h₁ : u 161=(d : ℤ)) (h₄ : u 164=(p : ℤ))
    (b : Basis u p B) (c : ∀ i j, Rational.Pair u (LLL.uBase p m d+2*(j.val*d+i.val)) (U i j : ℚ)) :
    Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.initialData B U).grid) u := by
  apply entry (LLL.layout p m d hp (fun _ => none)) _ (LLL.initialData B U).grid _ (heads u h₀ h₁ h₄)
  intro k q hit
  rcases k with (k|k)|k
  · cases k with
    | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact b i j
    | _ => contradiction
  · cases k <;> simp [LLL.initialData,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
  · cases k with
    | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact c i j
    | _ => contradiction

theorem dual {p m d : ℕ} (hp : 257<p) (B : Mat m d) (u : Memory)
    (h₀ : u 160=(m : ℤ)) (h₁ : u 161=(d : ℤ)) (h₄ : u 164=(p : ℤ)) (b : Basis u p B) :
    Represents ((SizePass.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (SlideDual.inputGrid B)) u := by
  apply entry (SizePass.layout p m d hp (fun _ => none)) _ (SlideDual.inputGrid B) _ (heads u h₀ h₁ h₄)
  intro k q hit
  rcases k with g|t
  · cases g with
    | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact b i j
    | _ => contradiction
  · cases t <;> contradiction

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArray
