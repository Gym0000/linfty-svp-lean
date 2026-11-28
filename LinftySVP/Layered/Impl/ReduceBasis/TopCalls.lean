import LinftySVP.Layered.Impl.ReduceBasis.TopChildFrame
import LinftySVP.Layered.Impl.ReduceBasis.TopProgram
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal
import LinftySVP.Layered.Impl.ReduceBasis.TopQueryCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.Marshal
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def Payload {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (u : Memory) :=
  SlideArray.Basis u (SlidePort.basisBase cp) a.basis ∧ (e=.install →
    ∀ i : Fin d, u (SlidePort.coeffBase cp m d+i.val)=a.coeff i)

def Caller {m d} (fp cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (values : ℕ → ℤ) (u : Memory) :=
  Ready fp cp values u ∧ Payload cp a e u ∧ u 1=257 ∧ u 257=(fp : ℤ)

def callArea (cp top : ℕ) := headerArea cp ∪ SlideInstall.region cp top ∪ {3}

private theorem seedSetup {m d} (a : SlidePort.Args m d) (e : SlidePort.Entry) (kind : e=.shortVia ∨ e=.install)
    (fp cp : ℕ) (hf : 257<fp) (room : fp+96 ≤ cp) (values : ℕ → ℤ) (same : Matches cp a e values) :
    Paid (seqs startTexts) (headerArea cp) (Caller fp cp a e values)
      (fun v => Represents (ArrayAudit.facts (SlidePort.seed cp a e)) v ∧ v 1=257 ∧ v 257=(fp : ℤ)) 96 := by
  let ready := (start fp cp values hf room).weaken (P' := Caller fp cp a e values) (fun _ h => h.1) (fun _ => id)
  apply SlideStraightCost.paid _ (show SlideStraightCost.price (seqs startTexts)=some 96 from by decide)
  apply SlideCount.retain ready (fun _ h => h)
  intro u v h fr out
  have prefixSafe (i : ℕ) (hi : cp+96 ≤ i) : v i=u i :=
    fr _ (by simp [headerArea]; omega)
  have head := canonical cp a e values same v out.1 out.2
  have b : SlideArray.Basis v (SlidePort.basisBase cp) a.basis := by
    intro i j
    have lo : cp+96 ≤ SlidePort.basisBase cp+2*(i.val*d+j.val) := Nat.le_add_right .. 
    exact ⟨(prefixSafe _ lo).trans (h.2.1.1 i j).num,(prefixSafe _ (by omega)).trans (h.2.1.1 i j).den⟩
  refine ⟨?_,(fr _ (by simp [headerArea]; omega)).trans h.2.2.1,(fr _ (by simp [headerArea]; omega)).trans h.2.2.2⟩
  rcases kind with rfl|rfl
  · exact shortSeed cp a v head b
  · apply installSeed cp a v head b
    intro i
    exact (prefixSafe _ (by dsimp [SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords]; omega)).trans
      (h.2.1.2 rfl i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.Marshal
