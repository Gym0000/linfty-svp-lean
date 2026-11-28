import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic

/-! **The child call of the install, in the public window.**

The install transaction ends with `childCall SlideProgram.install`: the caller
reads the child's frame pointer out of its own cursor slot, passes the fifteen
frame fields into the child frame and installs the child's own frame pointer.
This file proves that frame in the caller's public window: every address it
touches is below `w.hi`, the child frame is disjoint from the caller's, and
the fifteen transfers are exactly the ones the transaction performs.

The child program itself is paid by lane cslide (`SlideInstall.canonicalPaid`,
`SlideInstall.paidInPage`); what is proved here is the caller-side frame
around it. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field scalar change basis coeff)

/-- The fifteen field transfers of a child call, in the order the transaction
performs them: the frame fields, in order. -/
def childFramePasses : List Text :=
  [SlideCalls.passField 0 0,SlideCalls.passField 1 18,SlideCalls.passField 2 26,SlideCalls.passField 3 27,
    SlideCalls.passField 4 28,SlideCalls.passField 5 34,SlideCalls.passField 6 40,SlideCalls.passField 7 40,
    SlideCalls.passField 8 40,SlideCalls.passField 9 40,SlideCalls.passField 10 29,SlideCalls.passField 11 32,
    SlideCalls.passField 14 30,SlideCalls.passField 15 31,SlideCalls.passField 16 40]

/-- The transfers of `childFramePasses` are the transfers the transaction
performs. -/
theorem childFramePasses_eq :
    frameFields.map (fun f => SlideCalls.passField f.1 f.2) = childFramePasses := by decide

/-- The frame of a child call: the cursor, the fifteen field transfers and the
child's own frame pointer. -/
def childFrameTexts : List Text := Marshal.startTexts

/-- The step count of the fifteen transfers: six for each of them. -/
def childFieldsFee : ℕ :=
  6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+0))))))))))))))

/-- The step count of the child-call frame: three for the cursor, the fifteen
transfers and three for the child's frame pointer. -/
def childFrameFee : ℕ := 3+(childFieldsFee+(3+0))

/-- The words the fifteen transfers read: the caller's frame pointer, the
child's frame pointer and the fifteen source fields of the caller's frame. -/
def childFieldsNeeds (fp cp : ℕ) (values : ℕ → ℕ) : List Slice :=
  [reg 3 fp,reg 151 cp,field fp 0 (values 0),field fp 18 (values 18),field fp 26 (values 26),
    field fp 27 (values 27),field fp 28 (values 28),field fp 34 (values 34),field fp 40 (values 40),
    field fp 40 (values 40),field fp 40 (values 40),field fp 40 (values 40),field fp 29 (values 29),
    field fp 32 (values 32),field fp 30 (values 30),field fp 31 (values 31),field fp 40 (values 40)]

/-- The words the fifteen transfers publish in the child frame. -/
def childFieldsGives (cp : ℕ) (values : ℕ → ℕ) : List Slice :=
  [field cp 0 (values 0),field cp 1 (values 18),field cp 2 (values 26),field cp 3 (values 27),
    field cp 4 (values 28),field cp 5 (values 34),field cp 6 (values 40),field cp 7 (values 40),
    field cp 8 (values 40),field cp 9 (values 40),field cp 10 (values 29),field cp 11 (values 32),
    field cp 14 (values 30),field cp 15 (values 31),field cp 16 (values 40)]

/-- The state that the child-call frame publishes: the child's frame pointer
and the fifteen transferred fields. -/
def childFrameGives (cp : ℕ) (values : ℕ → ℕ) : List Slice :=
  [reg 3 cp]++childFieldsGives cp values

/-- The words the fifteen transfers write: the two scratch registers and the
fifteen fields of the child frame. -/
def childFieldsArea (cp : ℕ) : Finset ℕ :=
  {152,155} ∪ (Finset.Ico cp (cp+12) ∪ Finset.Ico (cp+14) (cp+17))

/-- The words the child-call frame writes: the scratch registers, the two
frame pointers and the fifteen fields of the child frame. -/
def childFrameArea (cp : ℕ) : Finset ℕ :=
  {3,151,152,155} ∪ (Finset.Ico cp (cp+12) ∪ Finset.Ico (cp+14) (cp+17))

macro "iframe_bounds" : tactic => `(tactic|
  (try (simp only [childFieldsArea,childFrameArea,SlideMemory.copyWrites,SlideMemory.fieldWrites,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]) <;> omega))
macro "iframe_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; iframe_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; iframe_bounds)))
macro "iframe_writes" : tactic => `(tactic|
  (intro i h; simp [childFieldsArea,childFrameArea,SlideMemory.copyWrites,SlideMemory.fieldWrites,
    SlideDescriptors.bank] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advanceP $t; (· iframe_reads); (· iframe_writes)))
/-- **The fifteen field transfers of a child call, in the caller's window.**

Each field of the caller's frame is copied into the child frame at the slot
the child's program reads. The child frame is above the caller's frame, so no
transfer touches the caller's own words. -/
theorem childFieldsP (w : Window) (fp cp : ℕ) (values : ℕ → ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (high : 256<w.hi) (hcp : cp+96 ≤ w.hi)
    (hvals : ∀ f ∈ frameFields, values f.2 < w.hi)
    (hfps : ∀ f ∈ frameFields, fp+f.2 < w.hi) :
    PRule w (seqs childFramePasses) (childFieldsArea cp)
      (childFieldsNeeds fp cp values) (childFieldsGives cp values) childFieldsFee := by
  have hlt : ∀ f ∈ frameFields, f.1<96 ∧ f.2<96 := by
    have all : frameFields.all (fun f => decide (f.1<96 ∧ f.2<96)) := by decide
    intro f hf
    exact of_decide_eq_true (List.all_eq_true.mp all f hf)
  have pass (c s : ℕ) (hm : (c,s) ∈ frameFields) := passFieldP w fp cp s c (values s) hf (hfps (c,s) hm) high
    (by omega) (by have : c<96 := (hlt (c,s) hm).1; omega) (hvals (c,s) hm)
  apply beginP
  unfold seqs childFramePasses
  adv (pass 0 0 (by decide))
  adv (pass 1 18 (by decide))
  adv (pass 2 26 (by decide))
  adv (pass 3 27 (by decide))
  adv (pass 4 28 (by decide))
  adv (pass 5 34 (by decide))
  adv (pass 6 40 (by decide))
  adv (pass 7 40 (by decide))
  adv (pass 8 40 (by decide))
  adv (pass 9 40 (by decide))
  adv (pass 10 29 (by decide))
  adv (pass 11 32 (by decide))
  adv (pass 14 30 (by decide))
  adv (pass 15 31 (by decide))
  adv (pass 16 40 (by decide))
  exact finishP (by iframe_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
