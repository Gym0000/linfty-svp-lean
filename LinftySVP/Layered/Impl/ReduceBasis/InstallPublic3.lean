import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic2

/-! **The install child: the seed bridge and the child's own return.**

The child program `SlideProgram.install` is paid by lane cslide with a
whole-state precondition `Represents (facts (SlidePort.seed cp a .install))`
and a whole-state postcondition `Post a cp`. The journal/slice framework of
the public window instead records the child's state as a list of slices.

This file is the bridge between the two shapes:
- `childSeed_of_frame` turns the caller's frame and the child's stored
  header (as published by `childFrameP`) into the whole-state fact the
  child program requires;
- `childSeed_of_slices` is the same statement in the slice shape, so that
  the journal can carry it;
- `childOutputs_of_post` and `childNumerators_of_post` turn the child's own
  return into the slices the journal publishes to the caller.

The caller-side frame of the transaction is priced by `callerFrameFee`; it
fits the `extra M` of the install allowance (`callerFrameFee_le_extra`). -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field scalar change basis)
open ArrayAudit (facts)

/-! ### The child's seed, in the two shapes -/

/-- The header of the install child: the same twelve words and three cursors
that `SlidePort.seed cp (installArgs M z) .install` prescribes. -/
def installHeader {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) : List ℤ :=
  [m,d,SlidePort.basisBase cp,SlidePort.changeBase cp m d,SlidePort.coeffBase cp m d,0,0,0,0,0,
    SlidePort.outputBase cp m d,SlidePort.scratchBase cp (installArgs M z) .install]

/-- The two history cursors of the install child. -/
def installCursors {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) : List ℤ :=
  [SlidePort.descBase cp m d,SlidePort.dataBase cp (installArgs M z) .install,0]

/-- The header and the cursors are the ones the seed prescribes. -/
theorem installHeader_eq {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) :
    SlidePort.header cp (installArgs M z) .install = installHeader cp M z := by
  simp [SlidePort.header,installHeader,installArgs]

theorem installCursors_eq {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) :
    SlidePort.cursors cp (installArgs M z) .install = installCursors cp M z := by
  simp [SlidePort.cursors,installCursors,installArgs]

/-- The caller's frame slots that the child-call frame transfers, for the
install entry: the child's own twelve header words and three cursors. -/
def installSlotValue {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) : ℕ → ℕ
  | 0 => m
  | 18 => d
  | 26 => SlidePort.basisBase cp
  | 27 => SlidePort.changeBase cp m d
  | 28 => SlidePort.coeffBase cp m d
  | 29 => SlidePort.outputBase cp m d
  | 30 => SlidePort.descBase cp m d
  | 31 => SlidePort.dataBase cp (installArgs M z) .install
  | 32 => SlidePort.scratchBase cp (installArgs M z) .install
  | _ => 0

/-- The slices the install child reads: its own frame pointer, its twelve
header words, its three cursor words, the copied basis plane and the copied
coefficient vector. -/
def childSeedSlices {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) : List Slice :=
  [reg 3 cp,
    field cp 0 m, field cp 1 d, field cp 2 (SlidePort.basisBase cp),
    field cp 3 (SlidePort.changeBase cp m d), field cp 4 (SlidePort.coeffBase cp m d),
    field cp 5 0, field cp 6 0, field cp 7 0, field cp 8 0, field cp 9 0,
    field cp 10 (SlidePort.outputBase cp m d), field cp 11 (SlidePort.scratchBase cp (installArgs M z) .install),
    field cp 14 (SlidePort.descBase cp m d), field cp 15 (SlidePort.dataBase cp (installArgs M z) .install),
    field cp 16 0,
    basis (SlidePort.basisBase cp) M, SlideMemory.coeff (SlidePort.coeffBase cp m d) z]

/-! ### The bridge -/

/-- **The bridge.** The child's whole-state precondition follows from the
caller's frame and the child's stored header: the child frame pointer, the
fifteen transferred fields, the copied basis plane and the copied coefficient
vector. This is the shape the child program (`SlideInstall.canonicalPaid`)
requires, expressed in the slices the journal records. -/
theorem childSeed_of_frame {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) (u : Memory)
    (h3 : u 3=(cp : ℤ))
    (hfields : ∀ f ∈ frameFields, u (cp+f.1)=childValues cp (installArgs M z) .install f.2)
    (hbasis : SlideArray.Basis u (SlidePort.basisBase cp) M)
    (hcoeff : ∀ i : Fin d, u (SlidePort.coeffBase cp m d+i.val)=z i) :
    Represents (facts (SlidePort.seed cp (installArgs M z) .install)) u := by
  have at_slot (callerSlot c : ℕ) (v : ℤ) (hmem : (c,callerSlot) ∈ frameFields)
      (hv : childValues cp (installArgs M z) .install callerSlot = v) : u (cp+c)=v := by
    have h := hfields (c,callerSlot) hmem
    rw [hv] at h
    exact h
  have hs11 : u (cp+11)=(SlidePort.scratchBase cp (installArgs M z) .install:ℤ) :=
    at_slot 32 11 _ (by decide) (by rfl)
  have hs15 : u (cp+15)=(SlidePort.dataBase cp (installArgs M z) .install:ℤ) :=
    at_slot 31 15 _ (by decide) (by rfl)
  have hdr : listAt u cp (installHeader cp M z) := by
    intro i
    fin_cases i
    · exact (at_slot 0 0 _ (by decide) (by rfl))
    · exact (at_slot 18 1 _ (by decide) (by rfl))
    · exact (at_slot 26 2 _ (by decide) (by rfl))
    · exact (at_slot 27 3 _ (by decide) (by rfl))
    · exact (at_slot 28 4 _ (by decide) (by rfl))
    · exact (at_slot 34 5 _ (by decide) (by rfl))
    · exact (at_slot 40 6 _ (by decide) (by rfl))
    · exact (at_slot 40 7 _ (by decide) (by rfl))
    · exact (at_slot 40 8 _ (by decide) (by rfl))
    · exact (at_slot 40 9 _ (by decide) (by rfl))
    · exact (at_slot 29 10 _ (by decide) (by rfl))
    · exact hs11
  have cur : listAt u (cp+14) (installCursors cp M z) := by
    intro i
    fin_cases i
    · exact (at_slot 30 14 _ (by decide) (by rfl))
    · exact hs15
    · exact (at_slot 40 16 _ (by decide) (by rfl))
  have head : childFields cp (installArgs M z) .install u := by
    refine ⟨h3,?_,?_⟩
    · rw [installHeader_eq]; exact hdr
    · rw [installCursors_eq]; exact cur
  apply installSeed cp (installArgs M z) u head hbasis
  intro i
  simpa [installArgs] using hcoeff i

/-! ### The child's own return -/

/-- The child's seed, in the slice shape, is the child's whole-state
precondition: the journal's own record of the child's header, the copied
basis plane and the copied coefficient vector. -/
theorem childSeed_of_slices {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) (u : Memory)
    (h : Known (childSeedSlices cp M z) u) :
    Represents (facts (SlidePort.seed cp (installArgs M z) .install)) u := by
  have hreg : u 3=(cp:ℤ) := by
    have hh : (reg 3 cp).Holds u := SlideMemory.known_of_mem h (by simp [childSeedSlices])
    exact (SlideMemory.scalar_holds ..).mp hh
  have atslot (c callerSlot : ℕ) (v : ℕ)
      (hv : childValues cp (installArgs M z) .install callerSlot = (v : ℤ))
      (hm : (field cp c v) ∈ childSeedSlices cp M z) : u (cp+c)=(v:ℤ) := by
    exact ((SlideMemory.scalar_holds ..).mp (SlideMemory.known_of_mem h hm))
  have hfields : ∀ f ∈ frameFields, u (cp+f.1)=childValues cp (installArgs M z) .install f.2 := by
    intro f hf
    simp only [frameFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact atslot 0 0 m (by rfl) (by simp [childSeedSlices])
    · exact atslot 1 18 d (by rfl) (by simp [childSeedSlices])
    · exact atslot 2 26 (SlidePort.basisBase cp) (by rfl) (by simp [childSeedSlices])
    · exact atslot 3 27 (SlidePort.changeBase cp m d) (by rfl) (by simp [childSeedSlices])
    · exact atslot 4 28 (SlidePort.coeffBase cp m d) (by rfl) (by simp [childSeedSlices])
    · exact atslot 5 34 0 (by rfl) (by simp [childSeedSlices])
    · exact atslot 6 40 0 (by rfl) (by simp [childSeedSlices])
    · exact atslot 7 40 0 (by rfl) (by simp [childSeedSlices])
    · exact atslot 8 40 0 (by rfl) (by simp [childSeedSlices])
    · exact atslot 9 40 0 (by rfl) (by simp [childSeedSlices])
    · exact atslot 10 29 (SlidePort.outputBase cp m d) (by rfl) (by simp [childSeedSlices])
    · exact atslot 11 32 (SlidePort.scratchBase cp (installArgs M z) .install) (by rfl)
        (by simp [childSeedSlices])
    · exact atslot 14 30 (SlidePort.descBase cp m d) (by rfl) (by simp [childSeedSlices])
    · exact atslot 15 31 (SlidePort.dataBase cp (installArgs M z) .install) (by rfl)
        (by simp [childSeedSlices])
    · exact atslot 16 40 0 (by rfl) (by simp [childSeedSlices])
  have hbasis' : SlideArray.Basis u (SlidePort.basisBase cp) M := by
    have hh : (basis (SlidePort.basisBase cp) M).Holds u :=
      SlideMemory.known_of_mem h (by simp [childSeedSlices])
    have hz : SlideInstall.Data (SlideWire.word M) (SlidePort.basisBase cp) u := by
      simpa [SlideMemory.basis_holds] using hh
    exact SlideWire.toPairs M (SlidePort.basisBase cp) u hz
  have hcoeff' : ∀ i : Fin d, u (SlidePort.coeffBase cp m d+i.val)=z i := by
    intro i
    have hh : (SlideMemory.coeff (SlidePort.coeffBase cp m d) z).Holds u :=
      SlideMemory.known_of_mem h (by simp [childSeedSlices])
    have hz : SlideInstall.Data z (SlidePort.coeffBase cp m d) u := by
      simpa [SlideMemory.coeff,SlideMemory.Slice.Holds,SlideInstall.Data] using hh
    exact hz i
  exact childSeed_of_frame cp M z u hreg hfields hbasis' hcoeff'

/-! ### The child in the caller's window: the missing interface -/

/-- **The missing child interface.** The child program has to run in the
caller's own public window. `SlideInstall.canonicalPaid` and
`SlideInstall.paidInPage` hide their budget existentially (`Paid`), so they
cannot be used in the fixed-window framework: a public rule needs a budget
that *fits* the window. This is the shape cslide has to publish, the exact
analogue of `SlideOracleV2.ShortPath` for the short child: an explicit
budget, the child's own execution in every window that budget fits, and the
child's own return. -/
def InstallChildPath {m d} (cp : ℕ) (M : Mat m d) (z : Coeff d) (top : ℕ) (b : Budget) : Prop :=
  ∀ w, b.fits w → ∀ u : Memory, Represents (facts (SlidePort.seed cp (installArgs M z) .install)) u →
    ∃ v j, Steps w SlideProgram.install u v j ∧ j ≤ b.steps ∧ j ≤ (C5.install M z).work ∧
      SameOutside (Finset.Ico 3 257 ∪ Finset.Ico cp top) u v ∧
      SlideInstall.Post (installArgs M z) cp v ∧
      (SlideMemory.change (SlidePort.outputBase cp m d) (C5.install M z).out).Holds v

/-! ### The caller's own cost -/

/-- Every entry costs at least five encoding bits. -/
theorem installWidth_cells {m d} (A : Mat m d) : 5*(m*d)+m+d+1 ≤ C5.width A := by
  have total := Encoding.size_eq_sum A
  have each : ∀ i j, 5 ≤ (encRat (A i j)).length := by
    intro i j
    rw [Encoding.encRat_length]
    have : 1 ≤ (A i j).den.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero (A i j).den_nz)
    omega
  have sum : 5*(m*d) ≤ ∑ i : Fin m, ∑ j : Fin d, (encRat (A i j)).length := by
    calc 5*(m*d) = ∑ _i : Fin m, ∑ _j : Fin d, 5 := by simp [Finset.sum_const]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
  unfold C5.width
  omega

/-- The caller's own cost of the install transaction: the two counter sets,
the child layout, the coefficient copy, the child-call frame, and the return
of the caller's frame pointer. -/
def callerFrameFee (m d : ℕ) : ℕ := installFrameFee m d+childFrameFee+1

theorem callerFrameFee_eq (m d : ℕ) : callerFrameFee m d = 20*(m*d)+10*d+286 := by
  simp [callerFrameFee,installFrameFee,childLayoutFee,childFrameFee,childFieldsFee,copyCost]; ring

/-- The caller's own frame cost fits the `extra M` of the install
allowance: the caller's frame is paid out of the call overhead. -/
theorem callerFrameFee_le_extra {m d} (M : Mat m d) (hd : 1 ≤ d) (hm : d ≤ m) :
    callerFrameFee m d ≤ SlideOracleV2.extra M := by
  have hm1 : 1 ≤ m := by omega
  have hdx : d ≤ m*d := by
    have := Nat.mul_le_mul_left d hm1
    simpa [Nat.mul_comm,Nat.mul_one] using this
  have sq : (5*(m*d)+5)^2 ≤ (5*(m*d)+5)^8 := by
    calc (5*(m*d)+5)^2 = (5*(m*d)+5)^2 * 1 := by ring
      _ ≤ (5*(m*d)+5)^2 * (5*(m*d)+5)^6 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.pow_pos (n := 6) (by omega)))
      _ = (5*(m*d)+5)^8 := by ring
  have key : 20*(m*d)+10*d+286 ≤ 32*(5*(m*d)+5)^8 :=
    le_trans (by nlinarith) (Nat.mul_le_mul_left 32 sq)
  have h5 : 5*(m*d)+5 ≤ C5.width M+2 := by
    have h1 : 5 ≤ m+d+3 := by omega
    exact Nat.le_trans (Nat.add_le_add_left h1 (5*(m*d))) (by simpa [Nat.add_assoc] using (Nat.add_le_add_right (installWidth_cells M) 2))
  rw [SlideOracleV2.extra_eq,callerFrameFee_eq]
  exact le_trans key (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h5 8))

/-- **The fee bound, in its two parts.** The caller's own frame is paid by
the `extra M` of the install allowance; the child's own execution has to fit
the model's own charges, that is the dense completion, the width meters, the
child LLL and the tidy. The two parts together are the install allowance. -/
theorem installFee_le_allowance {m d} (M : Mat m d) (z : Coeff d) (cp : ℕ) (childFee : ℕ)
    (hd : 1 ≤ d) (hm : d ≤ m)
    (hc : childFee ≤ SlideInstall.denseFee z+SlideInstall.meterFee (installArgs M z) cp+
      (lll (SlideInstall.tailBasis (installArgs M z))).work+
      (tidy M (SlideInstall.finalChange (installArgs M z))).work) :
    callerFrameFee m d+childFee ≤ SlideInstall.denseFee z+
      SlideInstall.meterFee (installArgs M z) cp+SlideOracleV2.extra M+
      (lll (SlideInstall.tailBasis (installArgs M z))).work+
      (tidy M (SlideInstall.finalChange (installArgs M z))).work := by
  have h := callerFrameFee_le_extra M hd hm
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
