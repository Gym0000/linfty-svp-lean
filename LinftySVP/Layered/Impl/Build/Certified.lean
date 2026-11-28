import LinftySVP.Layered.Impl.Build.RawIteration
import LinftySVP.Layered.Impl.Build.FuelRank
import LinftySVP.Layered.Impl.Build.CallMaximum

/-! C9 positive-depth certificate and frozen field. Its only image-dependent
runtime parameters are the three installed child calls and their packet postconditions. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open scoped Classical
open private Fuel.Represents Fuel.measure Fuel.represented_le Fuel.zero_measure Fuel.positive
  from LinftySVP.Layered.Impl.Build.FuelRank

namespace Raw

/-- Convert the actual typed runtime calls to the weaker operational premises.
On a specified domain the ordinary child row and adapter composition supplies these calls. -/
def runsOfSites (s : Image) (x : Ctx) (sm : SmallSolution s.cutoff.value) (nw : NodeWordsBound x.r)
    (lw : ListWordsBound x.r) (co : s.CallAt x.r sm .offset) (cl : s.CallAt x.r sm .leaf)
    (cm : s.CallAt x.r sm .merge) : ChildRuns s x := by
  let runs := Fuel.callsOfSites s x sm nw lw co cl cm
  refine ⟨runs.bound,?_,?_,?_⟩
  · intro σ good _ fresh t live st
    apply Fuel.widen (runs.offset t live st) le_rfl
    rintro u ⟨ans,sup,ret⟩
    refine ⟨ans,⟨sup,?_⟩,ret⟩
    intro v he; subst ans
    have pos := good.top; rw [fresh] at pos
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have p : NodeAt x.r x.a x.d (k+1) σ.c := by simpa only [hk] using good.node
    exact ⟨nw _ _ _ _ (p.left sup),nw _ _ _ _ (p.right sup)⟩
  · intro σ good _ top t live st
    apply Fuel.widen (runs.leaf σ good top t live st) le_rfl
    rintro u ⟨ans,sup,ret⟩
    exact ⟨ans,⟨sup,fun ys he => lw _ _ _ _ good.node _ (leaf_result x σ good top ys (he ▸ sup))⟩,ret⟩
  · intro σ xs ys good _ top t live st
    apply Fuel.widen (runs.merge σ xs ys good top t live st) le_rfl
    rintro u ⟨ans,sup,ret⟩
    exact ⟨ans,⟨sup,fun zs he => lw _ _ _ _ good.node _ (merge_result x σ good xs ys top zs (he ▸ sup))⟩,ret⟩

def runsOfChildRows (s : Image) (x : Ctx) (sm : SmallSolution s.cutoff.value)
    (nw : NodeWordsBound x.r) (lw : ListWordsBound x.r)
    (children : ∀ site, site = Site.offset ∨ site = Site.leaf ∨ site = Site.merge →
      ∃ row : SlotCert s site.child, CodeRefines row x.r sm ∧ s.Adapters x.r sm site) : ChildRuns s x := by
  have call (site : Site) (used : site = .offset ∨ site = .leaf ∨ site = .merge) : s.CallAt x.r sm site := by
    obtain ⟨row,childRef,ad⟩ := children site used
    exact Basic.callAt_of_row s x.r sm site row childRef ad
  exact runsOfSites s x sm nw lw (call .offset (Or.inl rfl)) (call .leaf (Or.inr (Or.inl rfl)))
    (call .merge (Or.inr (Or.inr rfl)))

/-- This construction works for an arbitrary reduction, including a singular
basis selected by an unspecified reduction. The bound is fixed for every entry memory. -/
def iterations {s : Image} (own : Installed s) (x : Ctx) (calls : ChildRuns s x)
    (sm : SmallSolution s.cutoff.value) : Iterations s x.w (protocol x.r sm x.a x.w x.req) where
  invariant m := m 4 = 0 ∨ ∃ n, Fuel.Represents (x := x) (FrameAt x) m n
  rank := Fuel.measure (x := x) (FrameAt x)
  count := rank (root x)
  startBound := 8*unit x
  bodyBound := bodyBound x calls.bound
  start := by
    rintro m ⟨_,d,_,h⟩
    obtain ⟨u,k,path,paid,_,fr,one⟩ := start_active x m (packetData ⟨d,h⟩)
    have ready : Fuel.Ready (FrameAt x) (root x) u := ⟨⟨fr,root_words x⟩,root_good x,one⟩
    exact ⟨u,k,own.start ▸ path,paid,Or.inr ⟨_,_,ready,rfl⟩,Fuel.represented_le ready⟩
  guard := by
    rintro m (zero|h)
    · simp [zero,Fuel.zero_measure (x := x) (F := FrameAt x) zero]
    · obtain ⟨σ,ready,eqn⟩ := Nat.find_spec h
      have pos := Fuel.positive (x := x) σ
      simp only [Fuel.measure,dite_eq_left h,ready.2.2]; omega
  iteration := by
    intro t inv pos live
    rcases inv with zero|h
    · omega
    obtain ⟨σ,ready,eqn⟩ := Nat.find_spec h
    obtain ⟨law,st,ret⟩ := iteration own calls σ t live ready.1
    refine ⟨law,st,?_⟩
    intro z hz
    have low := lower_ctl (ret z hz)
    have eqm : Fuel.measure (x := x) (FrameAt x) t.mem = rank σ := by simp only [Fuel.measure,dite_eq_left h,eqn]
    rw [eqm]
    rcases low with stop|⟨τ,next,lt⟩
    · exact ⟨Or.inl stop,by rw [Fuel.zero_measure (x := x) (F := FrameAt x) stop]; exact Fuel.positive (x := x) σ⟩
    · exact ⟨Or.inr ⟨_,_,next,rfl⟩,(Fuel.represented_le next).trans_lt lt⟩
end Raw

def emptyIterations {s : Image} {w : Window} {p : Protocol} (empty : ∀ m, ¬p.entry m) : Iterations s w p where
  invariant _ := False
  rank _ := 0
  count := 0
  startBound := 0
  bodyBound := 0
  start m h := (empty m h).elim
  guard _ h := h.elim
  iteration _ h := h.elim

theorem physicalCorrect : Correct code :=
  correctOfKernels (fun x hr _ _ _ => RightCore.kernel x hr)

namespace Certified

end Certified

end LinftySVP.Layered.Main.Impl.Build
