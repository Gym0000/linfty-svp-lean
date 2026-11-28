import LinftySVP.Layered.Impl.Build.Layout
import LinftySVP.Layered.Impl.Build.ReturnFuel

/-! A common fuel over all staged packets follows from a fuel for each packet:
the frozen packet capacity and word bound give a finite input set. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Fuel
open Algorithm Structured Model Kit Compose
open scoped Classical

private def alphabet (a : Input) : Finset ℤ :=
  let H : ℕ := 2^(payloadBits a)
  Finset.Icc (-(H : ℤ)) (H : ℤ)

private def packets (A : Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | j+1 => insert [] ((A ×ˢ packets A j).image (fun p => p.1 :: p.2))

private theorem mem_bounded {A : Finset ℤ} {ws : List ℤ} {j : ℕ} (len : ws.length ≤ j)
    (w : ∀ z ∈ ws, z ∈ A) : ws ∈ packets A j := by
  induction j generalizing ws with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (show ws.length = 0 by omega)
    exact Finset.mem_singleton_self _
  | succ j ih =>
    cases ws with
    | nil => exact Finset.mem_insert_self _ _
    | cons z zs =>
      have tail := ih (show zs.length ≤ j by simpa using len) (fun v hv => w v (List.mem_cons_of_mem z hv))
      exact Finset.mem_insert_of_mem (s := (A ×ˢ packets A j).image (fun p => p.1 :: p.2))
        (Finset.mem_image.mpr ⟨(z,zs),(Finset.mem_product.mpr ⟨w z List.mem_cons_self,tail⟩),rfl⟩)

private theorem mem_packets {a : Input} {ws : List ℤ} {j : ℕ} (len : ws.length ≤ j)
    (w : WordBound a ws) : ws ∈ packets (alphabet a) j := by
  apply mem_bounded len
  intro z hz
  have less := Nat.size_le.mp (w z hz)
  simp only [alphabet,Finset.mem_Icc]
  omega

attribute [local irreducible] alphabet packets

private def StopsOn (s : Image) (x : Ctx) (site : Site) (ws : List ℤ) (K : ℕ) :=
  ∀ t : State, t.halted = false → StagedAt x.w x.child x.payload ws t.mem →
    Basic.Within (lowered (s.call site (s.text site.child))) t K

private def packetBound (s : Image) (x : Ctx) (site : Site) (ws : List ℤ) :=
  if h : ∃ K, StopsOn s x site ws K then Nat.find h else 0

private def maximum (s : Image) (x : Ctx) (site : Site) :=
  (packets (alphabet x.a) x.stride).sup (packetBound s x site)

/-- Bound only the machine fuel over the finite set. Transport the actual
typed return and its frame with uniqueness of the stopping law. -/
private theorem common {s x site ws α} {enc : α → List ℤ} {accept : α → Prop}
    (len : ws.length ≤ x.stride) (words : WordBound x.a ws)
    (each : ∃ K, WireRun s x site ws enc accept K) :
    WireRun s x site ws enc accept (maximum s x site) := by
  obtain ⟨K,atK⟩ := each
  have existsK : ∃ N, StopsOn s x site ws N := ⟨K,fun t hl hs => by
    obtain ⟨law,h,_⟩ := atK t hl hs
    exact ⟨law,h⟩⟩
  have hm : ws ∈ packets (alphabet x.a) x.stride := mem_packets len words
  have le := Finset.le_sup (s := packets (alphabet x.a) x.stride) (f := packetBound s x site) hm
  unfold packetBound at le
  rw [dite_eq_left existsK] at le
  intro t hl hs
  obtain ⟨law,st,ret⟩ := atK t hl hs
  obtain ⟨law',h⟩ := Nat.find_spec existsK t hl hs
  obtain rfl := StopsAt.unique (show StopsAt Main.ctl _ t law from ⟨_,st⟩) ⟨_,h⟩
  exact ⟨law,h.mono le,ret⟩

private theorem wire_mono {s x site ws α} {enc : α → List ℤ} {accept : α → Prop} {K N : ℕ}
    (h : WireRun s x site ws enc accept K) (le : K ≤ N) : WireRun s x site ws enc accept N :=
  fun st live hs => widen (h st live hs) le (fun _ p => p)

/-- Obtain the runtime witnesses for a specified reduction from just the three
installed calls. The calls may themselves have been assembled from individual child rows. -/
def callsOfSites (s : Image) (x : Ctx) (sm : SmallSolution s.cutoff.value)
    (nw : NodeWordsBound x.r) (lw : ListWordsBound x.r) (co : s.CallAt x.r sm .offset)
    (cl : s.CallAt x.r sm .leaf) (cm : s.CallAt x.r sm .merge) : Calls s x := by
  let a := maximum s x .offset
  let b := maximum s x .leaf
  let c := maximum s x .merge
  have available : s.available x.r x.req x.w := ⟨x.call,by intro e; cases e⟩
  refine ⟨a+b+c,?_,?_,?_⟩
  · have avail := shift_available x (root x) (root_good x)
    have room := (shiftReq x).room (show (shiftReq x).listsFit from trivial)
    apply wire_mono (K := a) _ (by omega)
    apply common (by change _ ≤ page x.a.n x.a.S; omega) avail.2
    exact uniform_wire_call s x.r sm .offset co x.w x.req (shiftReq x) available x.fits trivial
      avail.1 avail.2 (by intro e; cases e) _ _ (fun _ => rfl)
  · intro σ good top
    have avail := leaf_available x σ good top nw
    have room := (leafReq x σ).room (show (leafReq x σ).listsFit from trivial)
    apply wire_mono (K := b) _ (by omega)
    apply common (by change _ ≤ page x.a.n x.a.S; omega) avail.2
    exact uniform_wire_call s x.r sm .leaf cl x.w x.req (leafReq x σ) available x.fits trivial
      avail.1 avail.2 (by intro e; cases e) _ _ (fun _ => rfl)
  · intro σ xs ys good top
    have avail := merge_available x σ good xs ys top lw
    have room := (mergeReq x σ xs ys).room ((mergeReq x σ xs ys).listsFit_of_domain _ avail.1)
    apply wire_mono (K := c) _ (by omega)
    apply common (by change _ ≤ page x.a.n x.a.S; omega) avail.2
    exact uniform_wire_call s x.r sm .merge cm x.w x.req (mergeReq x σ xs ys) available x.fits trivial
      avail.1 avail.2 (by intro e; cases e) _ _ (fun _ => rfl)

end LinftySVP.Layered.Main.Impl.Build.Fuel
