import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortCall

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known Journal reg field basis)

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_layout_reads); (· intro i h; top_layout_bounds)))
/-- Public layout for an arbitrary nonempty history reservation. The exact
write set keeps register 3, the parent cursor and the source basis parked. -/
theorem fillChildLayoutP (w : Window) {m d} (B : Mat m d) (fp cp src N : ℕ)
    (positive : 0<d) (hf : 257<fp) (space : fp+96 ≤ cp) (sh : fp+96 ≤ src) (se : src+2*(m*d) ≤ cp)
    (cap : (childAddrs cp m d N).scratch+((m+m+1)*d)+m+d+N+1 ≤ w.hi)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    PRule w childLayout (layoutArea fp cp m d)
      [reg 3 fp,field fp 11 cp,field fp 0 m,field fp 18 d,field fp 35 N,field fp 19 src,basis src B]
      (layoutOutputs fp (childAddrs cp m d N) B) (childLayoutFee m d) := by
  let ba := cp+96
  let ch := ba+(m*d+m*d)
  let co := ch+(d*d+d*d)
  let ou := co+d
  let ds := ou+(d*d+d*d)
  let da := ds+N*5
  let sc := da+N*((m+m+1)*d)
  have eq : childAddrs cp m d N=⟨ba,ch,co,ou,ds,da,sc⟩ := by
    dsimp only [childAddrs,ba,ch,co,ou,ds,da,sc]
    congr 1 <;> ring
  have stop : sc+((m+m+1)*d)+m+d+N+1 ≤ w.hi := by rwa [eq] at cap
  have bounds : ba<w.hi ∧ ch<w.hi ∧ co<w.hi ∧ ou<w.hi ∧ ds<w.hi ∧ da<w.hi ∧ sc<w.hi ∧
      m*d+m*d<w.hi ∧ d*d+d*d<w.hi ∧ N*5<w.hi ∧ N*((m+m+1)*d)<w.hi := by
    dsimp [sc,da,ds,ou,co,ch,ba] at stop ⊢; omega
  have ends : fp+50<w.hi ∧ src<w.hi ∧ src+2*(m*d) ≤ w.hi ∧ ba+2*(m*d) ≤ w.hi := by
    dsimp [ba,ch] at bounds ⊢; omega
  have little : m<w.hi ∧ d<w.hi ∧ N<w.hi ∧ m+m<w.hi ∧ m+m+1<w.hi ∧ (m+m+1)*d<w.hi := by
    have le : m+m+1 ≤ (m+m+1)*d := Nat.le_mul_of_pos_right _ positive
    omega
  rw [eq]
  apply beginP
  unfold childLayoutFee childLayout
  stp advanceP (offsetP w fp 26 11 cp 96 hf (by omega) (by omega) bounds.1)
  stp advanceP (twoWordsP w fp 36 0 18 m d hf (by omega) (by omega) (by omega) little.1 little.2.1 (by omega))
  stp advanceP (addSlotP w fp 27 26 36 ba (m*d+m*d) hf (by omega) (by omega) (by omega) (by exact bounds.2.1))
  stp advanceP (twoWordsP w fp 37 18 18 d d hf (by omega) (by omega) (by omega) little.2.1 little.2.1 (by omega))
  stp advanceP (addSlotP w fp 28 27 37 ch (d*d+d*d) hf (by omega) (by omega) (by omega) (by exact bounds.2.2.1))
  stp advanceP (addSlotP w fp 29 28 18 co d hf (by omega) (by omega) (by omega) (by exact bounds.2.2.2.1))
  stp advanceP (addSlotP w fp 30 29 37 ou (d*d+d*d) hf (by omega) (by omega) (by omega) (by exact bounds.2.2.2.2.1))
  stp advanceP (setP w fp 38 5 hf (by omega) (by omega))
  stp advanceP (mulSlotP w fp 38 35 38 N 5 hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP (addSlotP w fp 31 30 38 ds (N*5) hf (by omega) (by omega) (by omega) (by exact bounds.2.2.2.2.2.1))
  stp advanceP (addSlotP w fp 38 0 0 m m hf (by omega) (by omega) (by omega) (by omega))
  stp advanceP (offsetP w fp 38 38 (m+m) 1 hf (by omega) (by omega) (by omega))
  stp advanceP (mulSlotP w fp 38 38 18 (m+m+1) d hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP (mulSlotP w fp 38 35 38 N ((m+m+1)*d) hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP (addSlotP w fp 32 31 38 da (N*((m+m+1)*d)) hf (by omega) (by omega) (by omega) (by exact bounds.2.2.2.2.2.2.1))
  apply advanceP (copyPlaneP w B fp 0 18 19 26 src ba hf (by omega) (by dsimp [ba]; omega)
    (Or.inr (by omega)) (by decide) (by decide) (Or.inr (by dsimp [ba]; omega)) ends.1
    (by decide) (by decide) (by decide) (by decide) little.1 little.2.1 ends.2.2.1 ends.2.2.2 ends.2.1 bounds.1 wide)
  · top_layout_reads
  · intro i h; dsimp only [ba] at h; top_layout_bounds
  exact finishP (by top_layout_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
