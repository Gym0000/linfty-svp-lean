import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Root

/-! Window-local safety and recovery of the existing same-run invariants.
No budget is selected after inspecting an arbitrary memory completion. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known reg field)

def Safety (w : Window) (t : Text) (P : Memory → Prop) : Prop :=
  ∀ u, P u → ∃ v k, Steps w t u v k

def Runs (w : Window) (t : Text) (P Q : Memory → Prop) : Prop :=
  ∀ u, P u → ∃ v k, Steps w t u v k ∧ Q v

theorem Runs.safety {w t P Q} (h : Runs w t P Q) : Safety w t P := by
  intro u hu
  obtain ⟨v,k,st,_⟩ := h u hu
  exact ⟨v,k,st⟩

theorem Runs.seq {w a b P Q R} (f : Runs w a P Q) (g : Runs w b Q R) :
    Runs w (.seq a b) P R := by
  intro u hu
  obtain ⟨v,k,st,hv⟩ := f u hu
  obtain ⟨z,j,tt,hz⟩ := g v hv
  exact ⟨z,k+j,st.seq tt,hz⟩

theorem Runs.weaken {w t P Q P' Q'} (f : Runs w t P Q)
    (pre : ∀ u, P' u → P u) (post : ∀ u, Q u → Q' u) : Runs w t P' Q' := by
  intro u hu
  obtain ⟨v,k,st,hv⟩ := f u (pre u hu)
  exact ⟨v,k,st,post v hv⟩

theorem Runs.before {w P Q R} (xs : List Text) (t : Text)
    (f : Runs w (seqs xs) P Q) (g : Runs w t Q R) :
    Runs w (SlideLink.before xs t) P R := by
  intro u hu
  obtain ⟨v,k,st,out⟩ := f.seq g u hu
  exact ⟨v,k,SlideLink.steps xs t st,out⟩

theorem skip (w : Window) (P : Memory → Prop) : Runs w .skip P P :=
  fun u hu => ⟨u,0,Steps.skip w u,hu⟩

/-- The reference run supplies the invariant and exterior on the very
same returned memory; safety is checked in the requested window. -/
theorem recover {w t D P Q} (spec : Fragment t D P Q) (safe : Safety w t P) :
    Runs w t P (fun v => Q v) := by
  obtain ⟨b,reference⟩ := spec
  intro u hu
  obtain ⟨v,k,st⟩ := safe u hu
  obtain ⟨z,j,other,_,_,out⟩ := reference b.window b.fits_window u hu
  have eq := uniqueMemory st other
  exact ⟨v,k,st,eq.symm ▸ out⟩

theorem ofPFrag {w t D P Q fee} (h : Top.PFrag w t D P Q fee) : Runs w t P Q := by
  intro u hu
  obtain ⟨v,k,st,_,_,out⟩ := h u hu
  exact ⟨v,k,st,out⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· glue_writes)))
/-- Multiplication used by the compact-square allocation. Its operands
are natural frame sizes; the result is checked before it is stored. -/
theorem mulSlotP (w : Window) (fp dst a b x y : ℕ) (hp : 257<fp)
    (sa : fp+a<w.hi) (sb : fp+b<w.hi) (sd : fp+dst<w.hi)
    (hx : x<w.hi) (hy : y<w.hi) (prod : x*y<w.hi) :
    Top.PRule w (SlideWorkspace.mulSlot dst a b) {152,153,155,fp+dst}
      [reg 3 fp,field fp a x,field fp b y] [field fp dst (x*y)] 10 := by
  have multiply : Top.PRule w (op (.mul 152 152 153)) {152}
      [reg 152 x,reg 153 y] [reg 152 (x*y)] 1 := by
    intro u h
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
    obtain ⟨ex,ey⟩ := h
    refine ⟨evalBlock [.mul 152 152 153] u,1,?_,le_rfl,?_,?_⟩
    · exact Steps.atom (.mul 152 152 153) (by simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ex,ey]
        window_close)
    · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
    · simp [SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ex,ey]
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(1+(3+0)))) ?_ (by omega)
  adv (Top.loadP w fp a x 152 hp sa hx)
  adv (Top.loadP w fp b y 153 hp sb hy)
  adv multiply
  adv (Top.storeP w fp dst (x*y) 152 (by decide) hp sd prod)
  exact Top.finishP (by glue_reads)

/-- Only the fields actually read by an action occur in this bound. -/
def ActionFits (fp top : ℕ) : SlideFrame.Action → Store → Prop
  | .skip,_ => True
  | .literal i n,_ => fp+i<top ∧ n<top
  | .copy i j,h => fp+i<top ∧ fp+j<top ∧ SlideFrame.number h j<top
  | .binary op i j k,h => fp+i<top ∧ fp+j<top ∧ fp+k<top ∧
      SlideFrame.number h j<top ∧ SlideFrame.number h k<top ∧
      op.natValue (SlideFrame.number h j) (SlideFrame.number h k)<top
  | .seq a b,h => ActionFits fp top a h ∧ ActionFits fp top b (a.eval h)

theorem action (w : Window) (fp : ℕ) (hp : 257<fp) (a : SlideFrame.Action) (h : Store)
    (ready : a.ready h) (fit : ActionFits fp w.hi a h) :
    Runs w a.text (SlideFrame.At fp h) (SlideFrame.At fp (a.eval h)) := by
  induction a generalizing h with
  | skip => exact skip w _
  | seq a b ia ib => exact (ia h ready.1 fit.1).seq (ib _ ready.2 fit.2)
  | literal i n =>
    apply recover (SlideFrame.Action.run (.literal i n) fp hp h ready)
    intro u hu
    apply (ofPFrag (Top.setP w fp i n hp fit.1 fit.2)).safety u
    simpa only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] using hu.pointer
  | copy i j =>
    apply recover (SlideFrame.Action.run (.copy i j) fp hp h ready)
    intro u hu
    apply (ofPFrag (Top.moveP w fp i j _ hp fit.2.1 fit.1 fit.2.2)).safety u
    simpa only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
      using And.intro hu.pointer (hu.values j _ ready.2)
  | binary op i j k =>
    apply recover (SlideFrame.Action.run (.binary op i j k) fp hp h ready)
    intro u hu
    have input : Known [reg 3 fp,field fp j (SlideFrame.number h j),field fp k (SlideFrame.number h k)] u := by
      simpa only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
        using And.intro hu.pointer (And.intro (hu.values j _ ready.2.1) (hu.values k _ ready.2.2))
    obtain ⟨si,sj,sk,hj,hk,hv⟩ := fit
    cases op with
    | add => exact (ofPFrag (Top.addSlotP w fp i j k _ _ hp sj sk si hv)).safety u input
    | mul => exact (ofPFrag (mulSlotP w fp i j k _ _ hp sj sk si hj hk hv)).safety u input
    | twiceMul =>
      exact (ofPFrag (Top.twoWordsP w fp i j k _ _ hp sj sk si hj hk
        (by simpa [SlideFrame.Bin.natValue,two_mul] using hv))).safety u input
    | sub => exact (ofPFrag (Top.subNatP w fp i j k _ _ hp sj sk si hj hk)).safety u input

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
