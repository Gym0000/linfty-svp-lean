import LinftySVP.Layered.Impl.Merge.Retention
import LinftySVP.Layered.Impl.Prime.Execution

/-! The seeded sampler, its bounded random loop, and its signed readback
share a single Returning. The frame argument protects arbitrary caller cells. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Draw
open Algorithm Structured Kit Model Pilot Constructors.Resources
open scoped Classical

def bound (a : Input) := CoordinateDraw.ops (q a.n).den (attempts a.n a.S)+27
def read (m : Memory) : Answer Bool :=
  if m 66 < 0 then .error .random else .ok (decide (0 < m 3))

private theorem decode (a : Input) (z : ℕ) (m : Memory)
    (f : m 3 = Retention.flag (Sampler.decision a z)) (s : m 66 = Retention.stop (Sampler.decision a z)) :
    read m = Sampler.decision a z := by
  by_cases h : 0 < z
  · by_cases c : z-1 < (q a.n).num.natAbs <;> simp [read,Sampler.decision,h,c,Retention.flag,Retention.stop] at *
    all_goals simp_all
  · have e : z = 0 := by omega
    subst z
    simp [read,Sampler.decision,Retention.flag,Retention.stop] at *
    simp_all [read] <;> omega

private theorem framed {P : HProp} {m : Memory} {d : Finset ℕ} (mem : P (Heap.slice d m)) (i : ℕ) (apart : i ∉ d) :
    holds (P ∗ (i ↦ₕ m i)) m := by
  refine ⟨_,slice_sep (Finset.disjoint_singleton_right.mpr apart) mem ?_⟩
  apply Heap.slice_congr
  intro j hj; obtain rfl := Finset.mem_singleton.mp hj; rfl

private theorem entry {P : HProp} {m : Memory} {d : Finset ℕ} (h : P (Heap.slice d m)) : holds (P ∗ emp) m :=
  by rw [sep_emp]; exact ⟨d,h⟩

private def core (a : Input) (w : Window) (m : Memory) (room : 257 ≤ w.hi) (wide : stdWidth a ≤ w.width)
    (input : (Sampler.port a).pre ((q a.n).den,attempts a.n a.S) (Heap.slice Retention.owned m)) :
    Prime.Execution w Sampler.core m (CoordinateDraw.ops (q a.n).den (attempts a.n a.S))
      (CoordinateDraw.model ((q a.n).den,attempts a.n a.S)).value (fun z => z 123)
      (fun z => SameOutside Retention.owned m z ∧ ∃ b : ℕ, z 123 = b ∧ b ≤ (q a.n).den) := by
  let port := Sampler.port a
  let cert := Sampler.certificate a
  let x := ((q a.n).den,attempts a.n a.S)
  have start : holds ((Sampler.port a).pre x ∗ emp) m := entry input
  have toEntry : ∀ u : Memory, u = m → port.entry u := by rintro _ rfl; exact ⟨x,holds_left start⟩
  refine ⟨cert.exec.strengthen toEntry,fun s hs => cert.bounded s (toEntry _ hs),?_,?_,?_,?_⟩
  · intro s hs z hz
    have ref := Sampler.contract a w room wide 0
    have pre : holds (port.pre x ∗ emp) s.mem := hs ▸ start
    change z ∈ (cert.exec.law s).support at hz
    constructor
    · intro i hi
      have fr : holds (port.pre x ∗ (i ↦ₕ m i)) s.mem := hs ▸ framed input i hi
      exact point_value (holds_right (ref.represents x s _ fr z hz))
    · have supported := ref.supported x s emp pre z hz
      change z.2.mem 123 ∈ (CoordinateDraw.model x).value.support at supported
      rw [CoordinateDraw.model_value _ _ (q a.n).den_pos] at supported
      obtain ⟨o,_,e⟩ := (PMF.mem_support_map_iff ..).mp supported
      cases o with
      | none => exact ⟨0,e.symm,Nat.zero_le _⟩
      | some i => exact ⟨i.val+1,by simpa [CoordinateDraw.tag] using e.symm,i.isLt⟩
  · intro s hs
    exact (Sampler.contract a w room wide 0).distribution x s emp (hs ▸ start)
  · intro L s hs live place z hz
    apply (Sampler.contract a w room wide L).time x s emp (hs ▸ start) live place z hz
    exact fun k hk => CoordinateDraw.model_ops _ _ _ hk
  · intro L prog s hs live placed place cells width hc hw
    exact (Sampler.contract a w room wide L).prefix x prog s emp (hs ▸ start) live placed place cells width hc hw

end LinftySVP.Layered.Main.Impl.Merge.Draw
