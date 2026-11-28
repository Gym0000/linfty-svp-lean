import LinftySVP.Layered.Impl.ReduceBasis.PlacementsShort

/-! Resource-only paths with an explicit address and operand allowance.
The old functional path and the new resource path are identified on the
same entry memory; unrelated scratch words remain arbitrary. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def Access (T X : ℕ) (t : Text) (P : Memory → Prop) : Prop :=
  ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width →
    ∀ u, P u → ∃ v k, Steps w t u v k

theorem Access.weaken {T X t P P'} (h : Access T X t P)
    (pre : ∀ u, P' u → P u) : Access T X t P' :=
  fun w top wide u hu => h w top wide u (pre u hu)

/-- The arbitrary budget of the semantic proof is used only in a separate
window. Equality of return memories transfers its postcondition and frame. -/
theorem Access.recover {T X t P Q D} (access : Access T X t P)
    (old : Fragment t D P Q) (w : Window) (top : T ≤ w.hi)
    (wide : X ≤ (w.env 0).width) (u : Memory) (hu : P u) :
    ∃ v k, Steps w t u v k ∧ SameOutside D u v ∧ Q v := by
  obtain ⟨v,k,path⟩ := access w top wide u hu
  obtain ⟨b,run⟩ := old
  obtain ⟨v',k',path',_,frame,out⟩ := run b.window b.fits_window u hu
  obtain rfl : v = v' := uniqueMemory path path'
  exact ⟨v,k,path,frame,out⟩

theorem Access.seq {T X a b P Q D} (first : Access T X a P)
    (old : Fragment a D P Q) (last : Access T X b Q) :
    Access T X (.seq a b) P := by
  intro w top wide u hu
  obtain ⟨v,i,st,_,hv⟩ := first.recover old w top wide u hu
  obtain ⟨z,j,rest⟩ := last w top wide v hv
  exact ⟨z,i+j,st.seq rest⟩

theorem Access.skip (T X : ℕ) (P : Memory → Prop) : Access T X .skip P :=
  fun w _ _ u _ => ⟨u,0,Steps.skip w u⟩

theorem Access.block {T X} (os : Ops) (P : Memory → Prop)
    (det : ∀ o ∈ os, ∀ r, o.lower bank 0 ≠ .fairBit r)
    (bound : ∀ u, P u → (blockBudget os u).top ≤ T ∧
      (blockBudget os u).width ≤ X) : Access T X (Layered.block os) P := by
  intro w top wide u hu
  have bd := bound u hu
  exact ⟨_,os.length,Steps.block os (safeOfFit os u det w
    ⟨bd.1.trans top,bd.2.trans wide⟩)⟩

theorem Access.inPage {a : Input} {fp T X t P}
    (h : Access T X t P) (top : T ≤ fp + page a.n a.S)
    (wide : X ≤ stdWidth a + addressBits (fp + page a.n a.S) + 2) :
    Placements.RunsInPage a fp t P :=
  fun w fit u hu => h w (top.trans fit.1) (wide.trans fit.2) u hu

/-- Explicit child size, including the offset from the parent page origin. -/
theorem nestedFits {a : Input} {fp p cells words : ℕ} {b : Budget}
    (top : b.top ≤ p + cells)
    (wide : b.width ≤ words + addressBits (p + cells) + 2)
    (room : p + cells ≤ fp + page a.n a.S) (word : words ≤ stdWidth a) :
    Top.RelativeBudget a fp b := by
  exact ⟨top.trans room,wide.trans (Nat.add_le_add_right
    (Nat.add_le_add word (Nat.size_le_size room)) 2)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
