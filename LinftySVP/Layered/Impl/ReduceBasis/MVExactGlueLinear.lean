import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

/-- Erase the zero-length joins in a straight piece of the installed code. -/
def glueOps : Text → Ops → Option Ops
  | .skip, rest => some rest
  | .atom i, rest => some (i::rest)
  | .seq a b, rest => (glueOps b rest).bind (glueOps a)
  | _, _ => none

private theorem linearPrefix (w : Window) (t : Text) {os rest : Ops} (eq : glueOps t rest=some os)
    (u : Memory) (h : safeBlock w os u) : ∃ v j, Steps w t u v j ∧ safeBlock w rest v := by
  induction t generalizing os rest u with
  | skip =>
    cases eq
    exact ⟨u,0,Steps.skip w u,h⟩
  | atom i =>
    cases eq
    exact ⟨_,1,Steps.atom i h.1 h.2.1,h.2.2⟩
  | seq a b ia ib =>
    obtain ⟨mid,bm,am⟩ : ∃ mid, glueOps b rest=some mid ∧ glueOps a mid=some os := by
      simpa only [glueOps,Option.bind_eq_some_iff] using eq
    obtain ⟨v,i,first,ready⟩ := ia am u h
    obtain ⟨z,j,second,out⟩ := ib bm v ready
    exact ⟨z,i+j,first.seq second,out⟩
  | ifPos => contradiction
  | whilePos => contradiction

theorem glueLinear {w t os u} (eq : glueOps t []=some os) (h : safeBlock w os u) :
    ∃ v k, Steps w t u v k := by
  obtain ⟨v,k,run,_⟩ := linearPrefix w t eq u h
  exact ⟨v,k,run⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
