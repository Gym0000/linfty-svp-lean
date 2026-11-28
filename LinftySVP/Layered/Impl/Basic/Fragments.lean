import LinftySVP.Layered.Impl.Basic
import LinftySVP.Layered.Impl.Basic.StartPath
import LinftySVP.Layered.Assembly.Image

/-! The caller-owned C12 paths and charges for the installed assembly image. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Model

/-- Uniform charges for the three loop parts and the seven call sites. -/
def charges (a : Input) : Charges :=
  ⟨startCost a, 17, 16*a.n+20, fun _ => prepCost a, fun _ => recvCost a⟩

/-- The packet reservation covers every caller-owned fragment for one scale,
including all seven call adapters and the loop bookkeeping. -/
theorem budget (a : Input) :
    (charges a).start+(charges a).finish+(charges a).next+(charges a).costs.total+18 ≤
      packetGlue a.n a.S := by
  unfold packetGlue
  generalize h : overhead a.n a.S = O
  have square : 1+a.n+a.n*a.n+a.S ≤ (a.n+a.S+1)^2 := by
    rw [pow_two, Nat.mul_add, Nat.mul_one]
    have products : a.n*a.n ≤ (a.n+a.S+1)*(a.n+a.S) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have overheadBound : 2500*(1+a.n+a.n*a.n+a.S) ≤ O := by
    rw [← h]
    change _ ≤ 10^60*(a.n+a.S+1)^128
    exact Nat.mul_le_mul (by decide : 2500 ≤ 10^60)
      (square.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have logBound : 448*(a.n*Lcap a.n) ≤ (4*a.n+16)*Lcap a.n*O := by
    rw [Nat.mul_comm 448]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have counted : (charges a).start+(charges a).finish+(charges a).next+(charges a).costs.total+18 ≤
      2500*(1+a.n+a.n*a.n+a.S)+448*(a.n*Lcap a.n) := by
    simp only [charges, Charges.costs, Costs.total, startCost, prepCost, recvCost, payCap, gridLen,
      logCap, Nat.mul_assoc 2]
    omega
  exact counted.trans (Nat.add_le_add overheadBound logBound)

private theorem prepare_installed (pc : Assembly.PendingCode) {site : Site}
    (mine : site.parent = .basic) : (Assembly.image pc).prepare site = prepareText site := by
  cases site <;> simp only [Site.parent, reduceCtorEq] at mine <;> rfl

private theorem receive_installed (pc : Assembly.PendingCode) {site : Site}
    (mine : site.parent = .basic) : (Assembly.image pc).receive site = receiveText site := by
  cases site <;> simp only [Site.parent, reduceCtorEq] at mine <;> rfl

/-- The complete deterministic fragments in the image used by the assembly. -/
theorem fragments (pc : Assembly.PendingCode) : Fragments (Assembly.image pc) charges where
  paths := by
    intro a w fit
    refine ⟨start_path fit, ?_, ?_, ?_, ?_⟩
    · intro site rem bw log m mine pos le bwLen shape cap words room _ home
      rw [prepare_installed pc mine]
      exact prepare_path fit site rem bw log m mine pos le bwLen shape cap words room home
    · intro site rem bw log y u mine _ bwLen ne words term cap cap' _ fits' res
      rw [receive_installed pc mine]
      exact receive_path fit site rem bw log y u mine bwLen ne words term cap cap' fits' res
    · intro rem bw log m pos le _ fits home
      exact next_path fit rem bw log m pos le fits home
    · exact finish_path fit
  budget := budget

end LinftySVP.Layered.Main.Impl.Basic

namespace LinftySVP.Layered.Main.Assembly
open Impl

end LinftySVP.Layered.Main.Assembly
