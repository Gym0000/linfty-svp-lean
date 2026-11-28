import LinftySVP.Layered.Impl.Amplify.Paths

/-! The start of C13: input size, child pointer, target and the incumbent. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls

theorem size_le_page (a : Input) : a.S ≤ page a.n a.S := by
  have h : a.S ≤ (a.n+a.S+2)^2048 :=
    (show a.S ≤ a.n+a.S+2 by omega).trans (Nat.le_self_pow (by decide) _)
  unfold page pageFactor
  calc a.S ≤ (4*a.n+16)*(hMajor a.n)^5+(a.n+a.S+2)^2048 := h.trans (Nat.le_add_left _ _)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

theorem size_le_width (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) : a.S ≤ (w.env 0).width := by
  have : a.S ≤ stdWidth a := by
    unfold stdWidth
    have := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
    omega
  exact this.trans (fit.trans (by simp [Window.env]; omega))

theorem regs_out {m u : Memory} (h : SameOutside (Finset.Ico 3 257) m u) {x : ℕ} (hx : x < 3 ∨ 257 ≤ x) :
    u x = m x := h x (by simp only [Finset.mem_Ico]; omega)

theorem start_path {a : Input} {w : Window} (fr : Frame a w) {m : Memory}
    (pk : PacketData w (seeded a) m) :
    ∃ u k, Steps w roundsStart m u k ∧ k ≤ 34*a.S+26*a.n+119 ∧ SameOutside (footprint w) m u ∧
      Head a w 0 (initial a.B a.valid) u := by
  have above := w.above
  have room := Frame.gap_room (a := a) (w := w)
  have croom := fr.child_room
  have cle := fr.child_le
  have lge := len_ge a
  have n1 := a.valid.1
  have frRoom := fr.room
  have two := Frame.two_pages a
  have g0 : gap a w = w.ptr+len a+1 := rfl
  have hlen : (seeded a).length = len a := rfl
  have input : Stored m w.ptr ((len a : ℤ)::seeded a) :=
    stored_cons.mpr ⟨pk.head,fun i hi => pk.word i hi⟩
  obtain ⟨hl,hn⟩ := input_reads input
  have SP := size_le_page a
  have SW := size_le_width a fr.fit
  have npos := page_pos a
  -- constants and dimension
  obtain ⟨s₁,f₁',c12,c13,c14,c15,c40⟩ := start_head (w := w) (m := m) (P := w.ptr) (n := a.n) above
    (by omega) (by omega) pk.base hn
  have f₁ := regs_frame f₁' (by decide)
  -- input size
  have basis := input_basis input
  rw [Merge.InputSize.basis] at basis
  have wordsData : Stored (evalBlock startHead m) (w.ptr+2) (Merge.InputSize.words a) := fun i hi =>
    (regs_out f₁ (by omega)).trans (by
      have := (stored_cons.mp basis).2 i hi
      rwa [show w.ptr+1+1+i = w.ptr+2+i by omega] at this)
  have wlen := Merge.InputSize.length a
  obtain ⟨u₂,k₂,s₂,kb₂,f₂',v80⟩ := Merge.InputSize.steps (w := w) a (evalBlock startHead m)
    ((regs_out f₁ (by omega)).trans pk.base) c40 c12 c13 c14 c15 wordsData (by omega) (by omega) SW
  have r₂ (x : ℕ) (hx : x ≠ 80 ∧ x ≠ 81 ∧ x ≠ 82 ∧ x ≠ 83 ∧ x ≠ 84 ∧ x ≠ 85 ∧ x ≠ 215 ∧ x ≠ 216 ∧ x ≠ 256) :
      u₂ x = evalBlock startHead m x :=
    f₂' x (by simp only [Merge.InputSize.writes,Merge.InputSize.scanWrites,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,ctl_eq]; omega)
  have f₂ := regs_frame f₂' (fun x hx => by
    simp only [Merge.InputSize.writes,Merge.InputSize.scanWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,ctl_eq] at hx
    omega)
  -- 3^n
  have wid3 : ∀ i ≤ a.n, (3^i).size ≤ (w.env 0).width := fun i hi => power_width a fr.fit (by omega) hi
  obtain ⟨u₃,s₃,f₃',v42⟩ := Merge.Powers.dynamic (w := w) (m := u₂) 42 15 40 3 a.n
    (by decide) (by decide) ((r₂ 15 (by omega)).trans c15) ((r₂ 40 (by omega)).trans c40)
    ((r₂ 12 (by omega)).trans c12) ((r₂ 13 (by omega)).trans c13) (by omega) (by omega) wid3
    (wid3 1 n1 |> fun h => by simpa using h)
  have r₃ (x : ℕ) (hx : x ≠ 42 ∧ x ≠ 212 ∧ x ≠ 256) : u₃ x = u₂ x :=
    f₃' x (by simp only [Finset.mem_insert,Finset.mem_singleton,ctl_eq]; omega)
  -- the list count of the address block
  obtain ⟨s₄,f₄,v58⟩ := count_zero (w := w) (m := u₃) (by omega)
  set u₄ := evalBlock [.const 58 0] u₃
  have r₄ (x : ℕ) (hx : x ≠ 58) : u₄ x = u₃ x := f₄ x (by simp only [Finset.mem_singleton]; omega)
  have r₁ (x : ℕ) (hx : x < 3 ∨ 257 ≤ x) : evalBlock startHead m x = m x := regs_out f₁ hx
  have base₄ : u₄ 1 = 257 := by
    rw [r₄ 1 (by omega),r₃ 1 (by omega),r₂ 1 (by omega),r₁ 1 (by omega)]; exact pk.brkReg
  have brk₄ : u₄ 257 = gap a w := by
    rw [r₄ 257 (by omega),r₃ 257 (by omega),r₂ 257 (by omega),r₁ 257 (by omega),pk.brk]; rfl
  -- child pointer
  obtain ⟨u₅,k₅,s₅,kb₅,f₅',out₅⟩ := Merge.Addresses.steps (w := w) a u₄ (gap a w) 0
    ((r₄ 40 (by omega)).trans ((r₃ 40 (by omega)).trans ((r₂ 40 (by omega)).trans c40)))
    ((r₄ 80 (by omega)).trans ((r₃ 80 (by omega)).trans v80))
    ((r₄ 42 (by omega)).trans v42) v58
    ((r₄ 12 (by omega)).trans ((r₃ 12 (by omega)).trans ((r₂ 12 (by omega)).trans c12)))
    ((r₄ 13 (by omega)).trans ((r₃ 13 (by omega)).trans ((r₂ 13 (by omega)).trans c13)))
    ((r₄ 14 (by omega)).trans ((r₃ 14 (by omega)).trans ((r₂ 14 (by omega)).trans c14)))
    base₄ brk₄ (by omega) (by omega) (Nat.zero_le _)
  have r₅ (x : ℕ) (hx : x ≠ 59 ∧ x ≠ 60 ∧ x ≠ 61 ∧ x ≠ 62 ∧ x ≠ 64 ∧ x ≠ 82 ∧ x ≠ 83 ∧ x ≠ 84 ∧
      x ≠ 85 ∧ x ≠ 213) : u₅ x = u₄ x :=
    f₅' x (by simp only [Merge.Addresses.writes,Finset.mem_insert,Finset.mem_singleton]; omega)
  have v64 : u₅ 64 = (child a w).ptr := by rw [out₅.child,(child_ptr a w)]
  -- X = (n+2)^n
  have r₅₄ (x : ℕ) (hx : x < 42 ∨ (42 < x ∧ x < 58) ∨ (64 < x ∧ x < 80) ∨ (85 < x ∧ x < 212))
      : u₅ x = u₃ x := by rw [r₅ x (by omega),r₄ x (by omega)]
  obtain ⟨s₆,f₆,v90⟩ := start_save (w := w) (m := u₅) (n := a.n)
    ((r₅₄ 40 (by omega)).trans ((r₃ 40 (by omega)).trans ((r₂ 40 (by omega)).trans c40)))
    ((r₅₄ 14 (by omega)).trans ((r₃ 14 (by omega)).trans ((r₂ 14 (by omega)).trans c14))) (by omega) (by omega)
  set u₆ := evalBlock startSave u₅
  have r₆ (x : ℕ) (hx : x ≠ 90) : u₆ x = u₅ x := f₆ x (by simp only [Finset.mem_singleton]; omega)
  have widX : ∀ i ≤ a.n, ((a.n+2)^i).size ≤ (w.env 0).width := fun i hi => power_width a fr.fit le_rfl hi
  obtain ⟨u₇,s₇,f₇',v91⟩ := Merge.Powers.dynamic (w := w) (m := u₆) 91 90 40 (a.n+2) a.n
    (by decide) (by decide) v90
    ((r₆ 40 (by omega)).trans ((r₅₄ 40 (by omega)).trans ((r₃ 40 (by omega)).trans ((r₂ 40 (by omega)).trans c40))))
    ((r₆ 12 (by omega)).trans ((r₅₄ 12 (by omega)).trans ((r₃ 12 (by omega)).trans ((r₂ 12 (by omega)).trans c12))))
    ((r₆ 13 (by omega)).trans ((r₅₄ 13 (by omega)).trans ((r₃ 13 (by omega)).trans ((r₂ 13 (by omega)).trans c13))))
    (by omega) (by omega) widX (by simpa using widX 1 n1)
  have r₇ (x : ℕ) (hx : x ≠ 91 ∧ x ≠ 212 ∧ x ≠ 256) : u₇ x = u₆ x :=
    f₇' x (by simp only [Finset.mem_insert,Finset.mem_singleton,ctl_eq]; omega)
  -- registers read by the store block
  have q (x : ℕ) (hx : x < 42 ∨ (42 < x ∧ x < 58) ∨ (64 < x ∧ x < 80) ∨ (85 < x ∧ x < 90))
      : u₇ x = u₂ x := by
    rw [r₇ x (by omega),r₆ x (by omega),r₅₄ x (by omega),r₃ x (by omega)]
  have q₁ (x : ℕ) (hx : x < 3 ∨ 257 ≤ x) : u₇ x = m x := by
    rw [r₇ x (by omega),r₆ x (by omega),r₅ x (by omega),r₄ x (by omega),r₃ x (by omega),
      r₂ x (by omega),r₁ x hx]
  have v1 : u₇ 1 = 257 := (q₁ 1 (by omega)).trans pk.brkReg
  have v257 : u₇ 257 = gap a w := (q₁ 257 (by omega)).trans (by rw [pk.brk]; rfl)
  have v64' : u₇ 64 = (child a w).ptr := (r₇ 64 (by omega)).trans ((r₆ 64 (by omega)).trans v64)
  have wX := target_word a fr.fit (z := (target a : ℤ)) (by simp; omega)
  obtain ⟨s₈,f₈,y0,y1,y2,y16,y17,y18⟩ := start_store (w := w) (m := u₇) (G := gap a w)
    (C := (child a w).ptr) (n := a.n) (x := (target a : ℤ)) v1 v257 v64' (by exact v91)
    ((q 13 (by omega)).trans ((r₂ 13 (by omega)).trans c13)) ((q 14 (by omega)).trans ((r₂ 14 (by omega)).trans c14))
    ((q 40 (by omega)).trans ((r₂ 40 (by omega)).trans c40)) (by omega) (by omega) (by omega) cle wX
  set u₈ := evalBlock startStore u₇
  have r₈ (x : ℕ) (hx : x ≠ 92 ∧ x ≠ 93 ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 16 ∧ x ≠ gap a w ∧ x ≠ gap a w+1 ∧
      x ≠ gap a w+2) : u₈ x = u₇ x :=
    f₈ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have wid : ∀ z ∈ wordsV (initial a.B a.valid).val, bits z ≤ (w.env 0).width :=
    fun z hz => payload_word fr.fit (incumbent_bits a _ le_rfl z hz)
  obtain ⟨u₉,c₉,f₉,st₉⟩ := Leaf.Copy.path (w := w) (xs := wordsV (initial a.B a.valid).val) (m := u₈)
    (src := gap a w-2*a.n) (dst := gap a w+3) (by omega) (by omega) (by rw [wordsV_len]; omega)
    (by rw [wordsV_len]; omega) (Or.inr (by rw [wordsV_len]; omega))
    ⟨y16,y17,by rw [wordsV_len]; exact y18⟩
    (stored_keep (input_initial input) (fun i hi => by
      rw [wordsV_len] at hi
      rw [r₈ _ (by omega),q₁ _ (by omega)])) wid
  rw [wordsV_len] at c₉ f₉
  have k₉ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) := f₉ x (copy_reg_out (by omega) hx)
  obtain ⟨s₁₀,f₁₀,z4⟩ := start_guard (w := w) (m := u₉) (x := (target a : ℤ))
    ((k₉ 91 (by omega)).trans ((r₈ 91 (by omega)).trans (by exact v91)))
    ((k₉ 13 (by omega)).trans ((r₈ 13 (by omega)).trans ((q 13 (by omega)).trans
      ((r₂ 13 (by omega)).trans c13)))) (by omega) wX
  set u₁₀ := evalBlock startGuard u₉
  have r₁₀ (x : ℕ) (hx : x ≠ 4) : u₁₀ x = u₉ x := f₁₀ x (by simp only [Finset.mem_singleton]; omega)
  -- everything below the gap's free cells is unchanged
  have keep (x : ℕ) (lo : 257 ≤ x) (hx : x < gap a w ∨ w.hi ≤ x) : u₁₀ x = m x := by
    rw [r₁₀ x (by omega),f₉ x (copy_outside (by omega) (by omega) (by omega)),r₈ x (by omega),
      q₁ x (by omega)]
  have keepR (x : ℕ) (hx : x < 3) : u₁₀ x = m x := by
    rw [r₁₀ x (by omega),k₉ x (by omega),r₈ x (by omega),q₁ x (by omega)]
  refine ⟨u₁₀,_,s₁.seq (s₂.seq (s₃.seq (s₄.seq (s₅.seq (s₆.seq (s₇.seq (s₈.seq (c₉.seq
    (s₁₀.seq (Steps.skip w _)))))))))),by omega,?_,?_⟩
  · intro x hx
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,not_or,not_and,not_lt] at hx
    by_cases low : x < 258
    · omega
    · by_cases lt : x < gap a w
      · exact keep x (by omega) (Or.inl lt)
      · exact keep x (by omega) (Or.inr (hx.2 (by omega)))
  · refine ⟨(keepR 0 (by omega)).trans pk.base,(keepR 1 (by omega)).trans pk.brkReg,
      (keepR 2 (by omega)).trans pk.top,by rw [z4]; simp,
      stored_keep input (fun i hi => keep _ (by omega) (Or.inl (by simp at hi; omega))),
      ⟨?_,?_,?_,?_⟩⟩
    · rw [r₁₀ _ (by omega),f₉ _ (copy_outside (by omega) (by omega) (Or.inl (by omega)))]; exact y0
    · rw [r₁₀ _ (by omega),f₉ _ (copy_outside (by omega) (by omega) (Or.inl (by omega)))]; exact y1
    · rw [r₁₀ _ (by omega),f₉ _ (copy_outside (by omega) (by omega) (Or.inl (by omega)))]; simpa using y2
    · exact fun i hi => by
        have hi' := hi; rw [wordsV_len] at hi'
        rw [r₁₀ _ (by omega)]; exact st₉ i hi

end LinftySVP.Layered.Main.Impl.Amplify
