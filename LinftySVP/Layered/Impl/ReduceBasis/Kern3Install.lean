import LinftySVP.Layered.Impl.ReduceBasis.Kern3Any
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Bounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open C5.Widths
open SlideMemory (reg basis change)

abbrev installBasis {a : Input} (A : RationalBasis a.n) (j : Fin a.n) :=
  installTail (Top.projectedBlock (rounds A j.val).out j)

theorem installStartWidths {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A) (j : Fin a.n)
    {T X p : ℕ} (top : requiredTop p (installBasis A j) ≤ T) (addr : T.size ≤ X) (wide : stdWidth a ≤ X) :
    StartWidths T X p a.n ((a.n-j.val)-1) (installBasis A j) := by
  have rank := tail_rank _ (projected_rank reach j) (by omega)
  exact startWidths_std _ rank (dimension a) (((Nat.sub_le ..).trans (Nat.sub_le ..)).trans (dimension a))
    (install_matrices reach j).tail (by decide) (install_initial_operands_std reach j).1 top addr wide

theorem installVisitBounds {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A) (j : Fin a.n)
    {X : ℕ} (wide : stdWidth a ≤ X) : VisitBounds X (installBasis A j) := by
  intro n M U ops pk v
  have rank := tail_rank _ (projected_rank reach j) (by omega)
  have dim : (a.n-j.val)-1 ≤ scale a := ((Nat.sub_le ..).trans (Nat.sub_le ..)).trans (dimension a)
  obtain ⟨eq,math,_⟩ := ShortPage.physical_visit v
  obtain ⟨_,kernel,_,_⟩ := install_pass_std reach j math
  have lovasz := (install_swap_operands_std reach j math).2.2.2
  have full := (ShortPage.visit_data v rank (dimension a) dim (install_matrices reach j).tail (by decide)).1
  have words := visitWidths_std v rank (dimension a) dim (install_matrices reach j).tail (by decide) wide
  exact ⟨chooseWidths_std full (eq ▸ kernel) wide (eq ▸ lovasz),_,_,words⟩

theorem installLLLRegsP (w : Window) {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (p : ℕ) (hp : 257<p) (top : requiredTop p (installBasis A j) ≤ w.hi)
    (wide : stdWidth a ≤ (w.env 0).width) :
    let B := installBasis A j
    let d := (a.n-j.val)-1
    Top.PRule w LLL.arrayCode (LLL.owned p a.n d) [reg 160 a.n,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p a.n d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p a.n d) (C5.lll B).out] (C5.lll B).work :=
  lllRegsP_any w _ p hp (SlideLLL.numerical hp _ (tail_rank _ (projected_rank reach j) (by omega)))
    (installStartWidths reach j top (window_bits w) wide) (installVisitBounds reach j wide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
