import LinftySVP.Layered.Impl.ReduceBasis.SlideChosenPrimalV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourArena
import LinftySVP.Layered.Impl.ReduceBasis.SlideOraclePortsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlidePrimal (Layout)

/-- Close the writable high endpoint over the finite, ordered log of this invocation.
The provider continues to use its own budget and writable interval at each call. -/
def ceiling {o : Oracle} (s : SlideOracleV2.Interface o) (calls : List Query) (p : ℕ) :=
  (calls.map (fun q => (s.area p q.basis).hi)).foldr max 0

theorem member_le {o : Oracle} (s : SlideOracleV2.Interface o) {calls : List Query}
    {q : Query} (mem : q ∈ calls) (p : ℕ) : (s.area p q.basis).hi ≤ ceiling s calls p := by
  induction calls with
  | nil => simp at mem
  | cons a tail ih =>
    change _ ≤ max (s.area p a.basis).hi (ceiling s tail p)
    rcases List.mem_cons.mp mem with rfl | later
    · exact le_max_left .. 
    · exact (ih later).trans (le_max_right ..)

structure Visit {o : Oracle} (s : SlideOracleV2.Interface o) (hi : ℕ → ℕ) {m d} (B : Mat m d) : Prop where
  admissible : SlideOracleV2.Admissible B
  below : ∀ p, (s.area p B).hi ≤ hi p

theorem visit {o : Oracle} (s : SlideOracleV2.Interface o) {m d k} (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (hq : 2 ≤ d-k) (hk : d-k ≤ k) (ex : ExactUpTo o k)
    (q : Query) (mem : q ∈ (C5.slide o B k).calls) :
    Visit s (ceiling s (C5.slide o B k).calls) q.basis := by
  refine ⟨SlideOracleV2.shortVia_calls o B ad k hq hk ex q ?_,member_le s mem⟩
  rw [SlideShort.model]
  exact List.mem_append_left _ mem

def primalTop {m d hist} (hi : ℕ → ℕ) (l : Layout m d hist) :=
  max (l.cp+96) (max (l.cp+2*(m*d)) (max (hi l.cp) (SlideInstall.ceiling l.child.work m d)))

theorem primal {m d hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ}
    (B : Mat m d) (l : Layout m d hist) (v : Visit s hi B) :
    Paid (SlidePrimalV2.text s.code) (SlideSingle.region l (primalTop hi l)) (SlidePrimal.entry l B)
      (SlideSingle.returned l (C5.primal o B)) (SlidePrimal.fee o B l+SlideOracleV2.extra B) := by
  let top := primalTop hi l
  have h₀ : l.cp+96 ≤ top := le_max_left ..
  have h₁ : l.cp+2*(m*d) ≤ top := (le_max_left ..).trans (le_max_right ..)
  have h₂ : (s.area l.cp B).hi ≤ top := (v.below l.cp).trans
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have h₃ : SlideInstall.ceiling l.child.work m d ≤ top := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  apply SlideInstall.keepPaid (SlidePrimalV2.run o s B l v.admissible) _ (fun _ h => h) (fun _ _ _ _ h => h)
  intro i h
  change i∈SlideSingle.region l top
  simp only [SlideSingle.region,Finset.mem_union,Finset.mem_Ico]
  primal_v2_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
