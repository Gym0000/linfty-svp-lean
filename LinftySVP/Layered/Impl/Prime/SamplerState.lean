import LinftySVP.Layered.Impl.Prime.Sampler

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime.Draw
open Algorithm Structured Model Kit Pilot
set_option maxRecDepth 4096

def cells : Finset ℕ := bankFootprint CoordinateDraw.bank 240 ∪ ({30} ∪ ({31} ∪ ({32} ∪ {33})))

/-- These are exactly the initialized registers needed to call the fair-bit
sampler from either nested loop. The old result can be arbitrary. -/
structure Ready (m r : ℕ) (hm : 0 < m) (x : Memory) : Prop where
  regs : ∀ i, x (slot i).val = CoordinateDraw.initialRegs (params m r hm (x 33)) i
  modulus : x 30 = m
  width : x 31 = Nat.clog 2 m
  retries : x 32 = r

private theorem atPoint {m : Memory} {i : ℕ} {v : ℤ} (h : m i = v) :
    (i ↦ₕ v) (Heap.slice {i} m) :=
  Heap.slice_congr fun _ ha => (Finset.mem_singleton.mp ha) ▸ h

theorem Ready.pre {m r hm x} (h : Ready m r hm x) :
    (protocol (params m r hm (x 33))).pre () (Heap.slice cells x) := by
  let c := params m r hm (x 33)
  refine ⟨rfl,?_⟩
  apply slice_sep (d₁ := bankFootprint CoordinateDraw.bank 240) (d₂ := {30} ∪ ({31} ∪ ({32} ∪ {33})))
    (by decide)
  · change Regs CoordinateDraw.bank 240 (CoordinateDraw.initialRegs c) _
    simpa [Regs,bankFootprint] using (slice_regs (bank := CoordinateDraw.bank) (base := 240)
      (holes := ∅) (v := CoordinateDraw.initialRegs c) (fun i _ => h.regs i))
  · exact slice_sep (by decide) (atPoint h.modulus)
      (slice_sep (by decide) (atPoint h.width) (slice_sep (by decide) (atPoint h.retries) (atPoint rfl)))

private def regAt : Fin 16 → CoordinateDraw.Reg :=
  ![.pm,.pw,.pr,.po,.modulus,.width,.trials,.left,.candidate,.weight,.result,.one,.digit,.edge,.keep,.tmp]

private theorem regAt_slot : ∀ j : Fin 16, (slot (regAt j)).val = 240+j.val := by decide

/-- A callable return only writes the result cell and compiler control, even
in the middle of another component's bank. -/
theorem returned {m r hm} (w : Window) (s : State) (h : Ready m r hm s.mem) (L : ℕ)
    (room : 257 ≤ w.hi) (bound : (params m r hm (s.mem 33)).W ≤ (w.env 0).width)
    {z : ℕ × State} (hz : z ∈ ((certificate m r hm (s.mem 33)).exec.law s).support) :
    SameOutside {33,256} s.mem z.2.mem ∧
      (z.2.mem 33 = 0 ∨ ∃ a < m, z.2.mem 33 = (a : ℤ)+1) := by
  let c := params m r hm (s.mem 33)
  have f := contract w m r hm (s.mem 33) L room bound
  have pre : holds ((protocol c).pre () ∗ emp) s.mem := by
    simpa using (show holds ((protocol c).pre ()) s.mem from ⟨cells,h.pre⟩)
  obtain ⟨dom,raw,_,hx⟩ := holds_left (f.represents () s emp pre z hz)
  have pp : holds (CoordinateDraw.post c raw) z.2.mem := ⟨dom,hx⟩
  have data := holds_right pp
  have outside (i : ℕ) (hi : i ∉ cells) : z.2.mem i = s.mem i := by
    have input : holds ((protocol c).pre () ∗ (i ↦ₕ s.mem i)) s.mem :=
      ⟨_,slice_sep (Finset.disjoint_singleton_right.mpr hi) h.pre (atPoint rfl)⟩
    exact point_value (holds_right (f.represents () s _ input z hz))
  constructor
  · intro i hi
    by_cases mem : i ∈ cells
    · rw [cells,Finset.mem_union] at mem
      rcases mem with reg|ports
      · change i ∈ insert 256 (Finset.Ico 240 256) at reg
        rcases Finset.mem_insert.mp reg with eq|idx
        · exact (hi (by simp [eq])).elim
        · obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp idx
          let j : Fin 16 := ⟨i-240,by omega⟩
          have eqn : i = (slot (regAt j)).val :=
            (show i = 240+j.val by dsimp [j]; omega).trans (regAt_slot j).symm
          rw [eqn]
          have got := regs_read (bank := CoordinateDraw.bank) (base := 240) (v := CoordinateDraw.initialRegs c)
            (holes := ∅) (holds_left pp) (regAt j) (by simp)
          exact got.trans (h.regs _).symm
      · simp only [Finset.mem_union,Finset.mem_singleton] at ports
        rcases ports with rfl|rfl|rfl|rfl
        · exact (point_value (holds_left data)).trans h.modulus.symm
        · exact (point_value (holds_left (holds_right data))).trans h.width.symm
        · exact (point_value (holds_left (holds_right (holds_right data)))).trans h.retries.symm
        · simp at hi
    · exact outside i mem
  · have hraw := CoordinateDraw.refines c L
    have supp := hraw.supported (m,r) s emp pre z hz
    rw [CoordinateDraw.model_value _ _ hm] at supp
    obtain ⟨o,_,code⟩ := (PMF.mem_support_map_iff ..).mp supp
    cases o with
    | none => exact Or.inl code.symm
    | some v => exact Or.inr ⟨v.val,v.isLt,code.symm⟩

theorem distribution {m r hm} (w : Window) (s : State) (h : Ready m r hm s.mem) (L : ℕ)
    (room : 257 ≤ w.hi) (bound : (params m r hm (s.mem 33)).W ≤ (w.env 0).width) :
    ((certificate m r hm (s.mem 33)).exec.law s).map (fun z => answer m (z.2.mem 33)) = (uniform m r).value := by
  apply (contract w m r hm (s.mem 33) L room bound).distribution () s emp
  simpa using (show holds ((protocol (params m r hm (s.mem 33))).pre ()) s.mem from ⟨cells,h.pre⟩)

end LinftySVP.Layered.Main.Impl.Prime.Draw
