import LinftySVP.Layered.Impl.Kit
import LinftySVP.Layered.Pilot.CoordinateDraw

/-! The same fair-bit loop serves candidate and witness draws. Its sixteen
registers occupy the high end of the component bank. The compiler control cell
is 256 in both allocations, including on every rejection edge. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit
namespace Draw
open Pilot

def slot (r : CoordinateDraw.Reg) : Fin 256 :=
  ⟨240 + r.ctorIdx, by cases r <;> decide⟩

def text : Text := CoordinateDraw.source.text.rename slot

/-- The four parameter/result cells are low bank words and stay disjoint
from the random loop's register block at 240. -/
def port : CoordinateDraw.Port → ℕ
  | .modulus => 30 | .width => 31 | .attempts => 32 | .output => 33

def params (m retries : ℕ) (hm : 0 < m) (old : ℤ) : CoordinateDraw.Params :=
  ⟨⟨240, port, old⟩, m, retries, hm⟩

def answer (m : ℕ) (z : ℤ) : Answer ℕ :=
  if 0 < z ∧ z.toNat-1 < m then .ok (z.toNat-1) else .error .random

def post (c : CoordinateDraw.Params) (y : Answer ℕ) : HProp :=
  hexists fun z : ℤ => fun h => answer c.m z = y ∧ CoordinateDraw.post c z h

def protocol (c : CoordinateDraw.Params) : Protocol :=
  ⟨Unit, Answer ℕ, fun _ => CoordinateDraw.pre c (c.m,c.r), post c,
    fun mem => answer c.m (CoordinateDraw.decode c mem), fun _ => uniform c.m c.r⟩

private theorem mapped_count {α β : Type} {f : α → β} {x : Comp α} {a : α} {k : ℕ}
    (h : (a,k) ∈ x.dist.support) : (f a,k) ∈ (mapC f x).dist.support := by
  apply (PMF.mem_support_bind_iff ..).mpr
  refine ⟨(a,k),h,(PMF.mem_support_map_iff ..).mpr ⟨(f a,0),?_,?_⟩⟩
  · exact (PMF.mem_support_pure_iff ..).mpr rfl
  · simp

def certificate (m retries : ℕ) (hm : 0 < m) (old : ℤ) :
    Certificate text (protocol (params m retries hm old)) := by
  let c := params m retries hm old
  let run := CoordinateDraw.execution c 0
  apply ofReturning (t := text) (protocol c) run (fun _ h => ⟨(m,retries),h.choose_spec⟩) (CoordinateDraw.ops m retries)
  intro s _
  rw [← CoordinateDraw.steps_eq m retries]
  apply LoopBlock.exec_bound

theorem contract (w : Window) (m retries : ℕ) (hm : 0 < m) (old : ℤ) (L : ℕ)
    (room : 257 ≤ w.hi) (width : (params m retries hm old).W ≤ (w.env 0).width) :
    Contract (certificate m retries hm old) w L := by
  let c := params m retries hm old
  have addr : c.top ≤ w.hi := room
  have wide : c.W ≤ (w.env L).width := width.trans (width_mono w L)
  have priceOK : c.unit L ≤ w.unit L :=
    price_mono (Nat.size_le_size (max_le_max_right L addr)) wide
  have spec := ((CoordinateDraw.refines c L).unit_mono priceOK).env_mono
    (d := w.env L) addr wide
  refine ⟨fun _ _ h => ⟨(),h⟩,?_,?_,?_,?_,?_⟩
  · rintro y mem ⟨d,z,eqn,rep⟩
    exact (congrArg (answer m) (spec.unique z mem ⟨d,rep⟩)).trans eqn
  · intro _ s F hs z hz
    apply holds_mono (sep_mono _ (fun _ h => h : F ⊢ₕ F)) (spec.represents (m,retries) s F hs z hz)
    intro heap hh
    exact ⟨_,rfl,hh⟩
  · intro _ s F hs
    change _ = (mapC (answer m) (CoordinateDraw.model (m,retries))).value
    rw [value_mapC, ← spec.distribution (m,retries) s F hs, PMF.map_comp]
    rfl
  · intro _ s F hs live place z hz K hk
    apply spec.time (m,retries) s F hs live place z hz K
    exact fun k mem => hk k (mapped_count (f := answer m) mem)
  · intro _ prog s F hs live placed place cells word hc hw
    exact spec.prefix (m,retries) prog s F hs live placed place cells word hc hw

end Draw
end LinftySVP.Layered.Main.Impl.Prime
