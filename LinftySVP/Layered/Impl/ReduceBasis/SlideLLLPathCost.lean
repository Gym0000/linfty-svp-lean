import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLSwapCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArrayCost
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def fragment {t a b} (f : Path t a b) : SlideSteps.Fragment t (temps ∪ f.changes) (Represents a) (Represents b) :=
  ⟨f.budget,fun w fit u hu => f.run w u fit hu⟩

noncomputable def kernelSteps {t a b} (f : Nonempty (Path t a b)) := SlideBudget.actual (fragment (Classical.choice f))

theorem kernel {t a b} (f : Nonempty (Path t a b)) : Within t a b (kernelSteps f) := by
  let p := Classical.choice f
  refine ⟨⟨{p.budget with steps := kernelSteps f},p.changes,?_⟩,le_rfl⟩
  intro w u fit hu; obtain ⟨v,j,st,_,fr,out⟩ := p.run w u fit hu
  exact ⟨v,j,st,(SlideBudget.actual_covers (fragment p)) u hu w v j st,fr,out⟩

theorem Within.yes {s u : Store} {r : Reg} {x : ℤ} {t e : Text} {n : ℕ} (on : 0<x) (read : s r.val=some x)
    (f : Within t s u n) : Within (.ifPos r t e) s u (1+n) := by
  obtain ⟨p,bd⟩ := f
  let b := (⟨1,257,bits x⟩ : Budget).join p.budget
  refine ⟨⟨b,p.changes,?_⟩,Nat.add_le_add_left bd 1⟩
  intro w m fit rep; obtain ⟨⟨cap,wide⟩,pf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,j,st,k,fr,out⟩ := p.run w m pf rep
  have val := rep _ _ read
  exact ⟨v,_,Steps.ifTrue (val ▸ on) cap (val ▸ wide) st,Nat.add_le_add_left k 1,fr,out⟩

theorem Within.no {s u : Store} {r : Reg} {x : ℤ} {t e : Text} {n : ℕ} (off : ¬0<x) (read : s r.val=some x)
    (hole : u ctl=none) (f : Within e s u n) : Within (.ifPos r t e) s u (3+n) := by
  obtain ⟨p,bd⟩ := f
  let b := (⟨3,257,bits x⟩ : Budget).join p.budget
  refine ⟨⟨b,p.changes,?_⟩,Nat.add_le_add_left bd 3⟩
  intro w m fit rep; obtain ⟨⟨cap,wide⟩,pf⟩ := Budget.fits_join.mp fit
  obtain ⟨v,j,st,k,fr,out⟩ := p.run w m pf rep
  have val := rep _ _ read
  refine ⟨_,_,Steps.ifFalse (val ▸ off) cap (val ▸ wide) st,by change 1+j+2≤3+p.budget.steps; omega,
    fr.update (Finset.mem_union_left _ (by simp [temps])) 1,?_⟩
  intro i z hz; by_cases eq : i=ctl
  · subst i; simp [hole] at hz
  · simpa [Finsupp.update_apply,eq] using out i z hz

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArrayCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost LLL Preprocessing FasterSVP.GDD26

noncomputable def passSteps {m d p} (hp : 257<p) (B A : Mat m d) (U : Change d) (n ops pk : ℕ) :=
  kernelSteps (chargedPath hp (fun _ => none) B A U (n+1) (ops+1) pk)

noncomputable def iterations {m d p} (hp : 257<p) (B : Mat m d) : ℕ → Mat m d → Change d → ℕ → ℕ → ℕ
  | 0,_,_,_,_ => 3
  | n+1,A,U,ops,pk =>
    let C := reduceSuffix A 0
    let V := updated A U
    let w := chargeWidth B A C V
    let work := passSteps hp B A U n ops pk
    match badPair C with
    | none => work+12
    | some (i,j) => work+4+swapFee m d+iterations hp B n (swap C i j) (swap V i j) (ops+arithmeticFee w) (max pk w)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
