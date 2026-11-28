import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearLoop
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearCVP
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearFrom

/-! Real runs with the full stored row pitch, actual enumeration count and
the end of the child arena. Both the window and the caller are arbitrary. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)

def enumX₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (zp ops pk : ℕ) :=
  enumWords₂ B t V ops pk + addressBits (enumTop m d zp) + 2

theorem enumX₂_size {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (zp ops pk : ℕ) :
    (enumTop m d zp).size ≤ enumX₂ B t V zp ops pk := by
  unfold enumX₂; change _ ≤ _+(enumTop m d zp).size+2; omega

theorem loopRunsAtWidth₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp zp ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp (zp + d))
    (sW : m = 0 ∨ d = 0 ∨ s.size ≤ enumX₂ B t V zp ops pk) :
    RunsW Enum.loop (UniformVEnum.LoopInput B t V p s tp vp zp (zp + d + 2 * m) (Enum.firstSlot zp m d) (2 ^ d)
      ⟨2 ^ d, Enum.seedTable (C5.cvp B V t).out, ops + (C5.cvp B V t).localOps + Enum.setupFee d, max pk (C5.cvp B V t).peak⟩)
      (enumTop m d zp) (enumX₂ B t V zp ops pk) := by
  let E := enumBase B t V
  let T := enumTop m d zp
  let X := enumX₂ B t V zp ops pk
  let F := ops + (C5.enumerate B V t).localOps
  obtain ⟨ep, big⟩ := past_facts zp m d
  have hz := lay.above
  have cap : 257 ≤ T := by dsimp [T, enumTop]; omega
  have addrW : T.size ≤ X := enumX₂_size B t V zp ops pk
  have mT : m ≤ T := by dsimp [T, enumTop]; omega
  have dT : d ≤ T := by dsimp [T, enumTop]; omega
  have powT : 2 ^ d ≤ T := by dsimp [T, enumTop]; omega
  have tableT : Enum.firstSlot zp m d + 2 ^ d * (d + 1) ≤ T := by
    dsimp [T, enumTop, Enum.firstSlot]; omega
  have hp : 257 < Enum.firstSlot zp m d := by unfold Enum.firstSlot; omega
  have wb : width B ≤ E := width_le_base B t V
  have wt : pwidth t ≤ E := pwidth_le_base B t V
  have wv : ∀ v ∈ V, zwidth v ≤ E := fun v hv => (le_coeffWords hv).trans (coeffWords_le_base B t V)
  have tw : TableW (Enum.seedTable (C5.cvp B V t).out) E :=
    (seed_tableW _).mono ((cvp_out_width B V t).trans (peak_le_base B t V))
  have pe := enumerate_peak B V t
  have el := enumerate_localOps B V t
  have pkE : (C5.enumerateLoop B V t (2 ^ d) (Enum.seedTable (C5.cvp B V t).out)).peak ≤ E := by
    have h1 : (Enum.enumeration B V t (C5.cvp B V t).out).peak ≤ (C5.enumerate B V t).peak := by omega
    exact h1.trans (peak_le_base B t V)
  have polyX : arithmeticWords₂ m d E + T.size ≤ X := by
    dsimp [X, enumX₂, enumWords₂, E, T]
    change _ + (enumTop m d zp).size ≤ _ + (enumTop m d zp).size + 2
    omega
  have FX : F.size ≤ X := (ledger_le_enumWords₂ B t V ops pk).trans (by dsimp [X, enumX₂]; omega)
  have tot : ops + (C5.cvp B V t).localOps + Enum.setupFee d +
      (C5.enumerateLoop B V t (2 ^ d) (Enum.seedTable (C5.cvp B V t).out)).localOps ≤ F := by
    dsimp [F]; unfold Enum.enumeration at el; omega
  have pkW : (max (max pk (C5.cvp B V t).peak)
      (C5.enumerateLoop B V t (2 ^ d) (Enum.seedTable (C5.cvp B V t).out)).peak).size ≤ X := by
    have h1 : max (max pk (C5.cvp B V t).peak) (Enum.enumeration B V t (C5.cvp B V t).out).peak =
        max pk (C5.enumerate B V t).peak := by omega
    change (max (max pk (C5.cvp B V t).peak) (Enum.enumeration B V t (C5.cvp B V t).out).peak).size ≤ X
    rw [h1]
    exact (peakLedger_le_enumWords₂ B t V ops pk).trans (by dsimp [X, enumX₂]; omega)
  have lenW : V.length.size ≤ X := by
    have h1 : V.length ≤ (C5.face B t V).localOps := face_localOps_ge_len B t V
    have h2 : (C5.face B t V).localOps ≤ (C5.cvp B V t).localOps := by have := (cvp_split B V t).1; omega
    have h3 : (C5.cvp B V t).localOps ≤ (C5.enumerate B V t).localOps := (cvp_le_enumerate B V t).1
    exact (Nat.size_le_size (by omega : V.length ≤ F)).trans FX
  have fuelW : (2 ^ d).size ≤ X := (Nat.size_le_size powT).trans addrW
  exact (enumerateLoopW₂ B t V p s tp vp zp (zp + d + 2 * m) (Enum.firstSlot zp m d) (2 ^ d) (2 ^ d)
    (Enum.seedTable (C5.cvp B V t).out) (ops + (C5.cvp B V t).localOps + Enum.setupFee d) (max pk (C5.cvp B V t).peak)
    T X E F cap mT dT powT tableT hp addrW sW lenW fuelW wb wt wv tw pkE polyX tot FX pkW)

theorem enumRuns_of_stride₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp zp ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp (zp+d))
    (sW : m=0 ∨ d=0 ∨ s.size ≤ enumX₂ B t V zp ops pk) :
    RunsW Enum.body (enumPre B t V p s tp vp zp ops pk) (enumTop m d zp) (enumX₂ B t V zp ops pk) := by
  let T := enumTop m d zp
  let X := enumX₂ B t V zp ops pk
  have width : enumWords₂ B t V ops pk + T.size + 2 ≤ X := le_rfl
  exact bodyRuns B t V p s tp vp zp ops pk T X lay le_rfl (enumX₂_size ..)
    (cvpRuns₂ B t V p s tp vp zp ops pk T X lay le_rfl width sW)
    (fromRuns₂ B t V p s tp vp zp ops pk T X lay le_rfl width
      (loopRunsAtWidth₂ B t V p s tp vp zp ops pk lay sW))

noncomputable def enumBudget₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk : ℕ) : Budget :=
  ⟨enumSteps B t V p s tp vp zp ops pk, enumTop m d zp, enumX₂ B t V zp ops pk⟩

theorem enumUniformIn_of_stride_le₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp zp ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp (zp+d)) (pitch : s ≤ enumTop m d zp) :
    ∃ D : Finset ℕ, FragmentIn Enum.body D (enumPre B t V p s tp vp zp ops pk) (fun _ => True)
      (enumBudget₂ B t V p s tp vp zp ops pk) := by
  have runs := enumRuns_of_stride₂ B t V p s tp vp zp ops pk lay
    (Or.inr (Or.inr ((Nat.size_le_size pitch).trans (enumX₂_size ..))))
  exact ⟨_,ofRuns ((UniformVEnum.enumerateU B t V p s tp vp zp ops pk lay).weaken (fun _ => id) (fun _ _ => trivial)) runs⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
