import LinftySVP.Layered.Impl.Amplify.Facts
import LinftySVP.Layered.Impl.Amplify.Blocks

/-! Deterministic paths of the owned C13 texts between the call boundaries. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls


theorem copy_outside {dst k x : ℕ} (lo : 20 < x) (ne : x ≠ 256) (out : x < dst ∨ dst+k ≤ x) :
    x ∉ Leaf.Copy.writes dst k := by
  simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega

theorem copy_sub {dst k : ℕ} {d : Finset ℕ} (sub : Finset.Ico dst (dst+k) ⊆ d) :
    Leaf.Copy.writes dst k ⊆ Finset.Ico 3 257 ∪ d := by
  intro x hx
  simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton] at hx
  rcases hx with hx|hx
  · exact Finset.mem_union_left _ (by simp only [Finset.mem_Ico]; omega)
  · exact Finset.mem_union_right _ (sub hx)

theorem regs_sub {d : Finset ℕ} (h : ∀ x ∈ d, 3 ≤ x ∧ x < 257) (D : Finset ℕ) :
    d ⊆ Finset.Ico 3 257 ∪ D := fun x hx => Finset.mem_union_left _ (by
  simp only [Finset.mem_Ico]; exact h x hx)

theorem out_regs {d : Finset ℕ} (h : ∀ x ∈ d, x < 257) {x : ℕ} (hx : 257 ≤ x) : x ∉ d :=
  fun hd => by have := h x hd; omega

/-- Facts available right after a call returned a packet at the child window. -/
theorem returned_regs {a : Input} {w : Window} {out : List ℤ} {m : Memory}
    (ret : PacketData (child a w) out (m.update 0 (child a w).ptr)) :
    m 1 = 257 ∧ m 2 = w.hi ∧ Stored m ((child a w).ptr+1) out := by
  refine ⟨?_,?_,fun i hi => ?_⟩
  · have := ret.brkReg; rwa [Finsupp.update_apply,if_neg (by decide)] at this
  · have := ret.top; rwa [Finsupp.update_apply,if_neg (by decide),child_hi] at this
  · have := ret.word i hi
    rwa [Finsupp.update_apply,if_neg (by omega)] at this

theorem next_path {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} (hj : j < R a)
    {b b' : Candidate a.B} (inc : incumbent a b') {m : Memory} (base : m 0 = w.ptr)
    (input : Stored m w.ptr ((len a : ℤ)::seeded a)) (slots : Slots a w j b m)
    (ret : PacketData (child a w) (wordsV b'.val) (m.update 0 (child a w).ptr)) :
    ∃ u k, Steps w roundNext m u k ∧ k ≤ 16*a.n+24 ∧
      SameOutside (Finset.Ico 3 257 ∪ gapCells (amp a) w (child a w)) m u ∧
      Head a w (j+1) b' u := by
  have above := w.above
  have room := Frame.gap_room (a := a) (w := w)
  have croom := fr.child_room
  have cp := child_ptr a w
  have cab := (child a w).above
  have lge := len_ge a
  have n1 := a.valid.1
  obtain ⟨hl,hn⟩ := input_reads input
  have g0 : gap a w = w.ptr+len a+1 := rfl
  have hlen : (seeded a).length = len a := rfl
  obtain ⟨brk,top,words⟩ := returned_regs ret
  obtain ⟨s₁,f₁,v16,v17,v18,v92,v13,v14⟩ := next_head (w := w) (m := m) (P := w.ptr) (L := len a)
    (G := gap a w) (C := (child a w).ptr) (n := a.n) ⟨g0,above,by omega,by omega,by omega,base,hl,hn,slots.child⟩
  have src : Stored (evalBlock nextHead m) ((child a w).ptr+1) (wordsV b'.val) :=
    stored_outside words f₁ (fun i _ => out_regs (by decide) (by omega))
  have wid : ∀ z ∈ wordsV b'.val, bits z ≤ (w.env 0).width :=
    fun z hz => payload_word fr.fit (incumbent_bits a b' inc z hz)
  obtain ⟨u₂,cp₂,f₂,st₂⟩ := Leaf.Copy.path (w := w) (xs := wordsV b'.val) (m := evalBlock nextHead m)
    (src := (child a w).ptr+1) (dst := gap a w+3) (by omega) (by omega)
    (by rw [wordsV_len]; omega) (by rw [wordsV_len]; omega) (Or.inl (by omega))
    ⟨v16,v17,by rw [wordsV_len]; exact v18⟩ src wid
  rw [wordsV_len] at cp₂ f₂
  have k92 := f₂ 92 (copy_outside (by decide) (by decide) (Or.inl (by omega)))
  have k13 := f₂ 13 (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)
  have k14 := f₂ 14 (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)
  have kP := f₂ (gap a w+2) (copy_outside (by omega) (by omega) (Or.inl (by omega)))
  have kX := f₂ (gap a w+1) (copy_outside (by omega) (by omega) (Or.inl (by omega)))
  have mP := (f₁ _ (out_regs (by decide) (show 257 ≤ gap a w+2 by omega))).trans slots.power
  have mX := (f₁ _ (out_regs (by decide) (show 257 ≤ gap a w+1 by omega))).trans slots.target
  have pj := power_le a hj.le
  have pj1 := power_le a (Nat.succ_le_of_lt hj)
  have pp : ((2^j : ℕ) : ℤ)+((2^j : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨s₃,f₃,v4,vP⟩ := next_tail (w := w) (m := u₂) (G := gap a w) (p := ((2^j : ℕ) : ℤ))
    (x := (target a : ℤ)) (k92.trans v92) (k13.trans v13) (k14.trans v14) (kP.trans mP) (kX.trans mX)
    (by omega) (by omega) (target_word a fr.fit (by simp; omega))
    (target_word a fr.fit (by rw [pp]; simp; omega)) (target_word a fr.fit (by simp; omega))
  rw [pp] at v4 vP
  have regs₃ : ∀ x ∈ ({94,95,96,97,4} : Finset ℕ), x < 257 := by decide
  refine ⟨_,_,s₁.seq (cp₂.seq (s₃.seq (Steps.skip w _))),by omega,?_,?_⟩
  · refine (f₁.mono (regs_sub (by decide) _)).trans ((f₂.mono (copy_sub ?_)).trans (f₃.mono ?_))
    · intro x hx; simp only [Finset.mem_Ico] at hx; exact gap_cells fr (by omega) (by omega)
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_right _ (gap_cells fr (by omega) (by omega))
  · -- the facts of the next loop head
    have out₂ (x : ℕ) (lo : 257 ≤ x) (hx : x < gap a w+3 ∨ gap a w+3+2*a.n ≤ x) (ne : x ≠ gap a w+2) :
        evalBlock nextTail u₂ x = m x := by
      have h1 := f₁ x (out_regs (by decide) lo)
      rw [f₃ x (by simp; omega),f₂ x (copy_outside (by omega) (by omega) hx),h1]
    have outR (x : ℕ) (ne : x ∈ ({0,1,2} : Finset ℕ)) : evalBlock nextTail u₂ x = m x := by
      have h2 := f₂ x (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites] at ne ⊢; omega)
      rw [f₃ x (by simp at ne ⊢; omega),h2,f₁ x (by simp at ne ⊢; omega)]
    refine ⟨(outR 0 (by simp)).trans base,(outR 1 (by simp)).trans brk,(outR 2 (by simp)).trans top,v4,
      stored_keep input (fun i hi => out₂ _ (by omega) (Or.inl (by simp at hi; omega)) (by simp at hi; omega)),
      ⟨(out₂ _ (by omega) (Or.inl (by omega)) (by omega)).trans slots.child,
       (out₂ _ (by omega) (Or.inl (by omega)) (by omega)).trans slots.target,vP,?_⟩⟩
    exact stored_outside st₂ f₃ (fun i hi => by rw [wordsV_len] at hi; simp; omega)

/-- Cells written while staging a child: registers, the break, the backlink
and the child page. -/
def stageCells (a : Input) (w : Window) : Finset ℕ :=
  Finset.Ico 3 258 ∪ Finset.Ico ((child a w).ptr-1) w.hi

theorem stage_cells_sub {a : Input} {w : Window} (fr : Frame a w) :
    stageCells a w ⊆ footprint w := by
  have := fr.child_le
  have := Frame.gap_lt (a := a) (w := w)
  have g0 : gap a w = w.ptr+len a+1 := rfl
  intro x hx
  simp only [stageCells,footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at hx ⊢
  omega

theorem stage_cells_gap {a : Input} {w : Window} {x : ℕ}
    (hx : x ∈ gapCells (amp a) w (child a w)) : x ∉ stageCells a w := by
  have above := w.above
  simp only [gapCells,gap_eq,gap,stageCells,Finset.mem_union,Finset.mem_Ico] at hx ⊢
  omega

/-- Facts of a staged call at the child window. -/
structure Staged (a : Input) (w : Window) (payload : List ℤ) (u : Memory) : Prop where
  base : u 0 = w.ptr
  cptr : u 7 = (child a w).ptr
  zero : u 8 = 0
  link : u ((child a w).ptr-1) = w.ptr
  input : Stored u w.ptr ((len a : ℤ)::seeded a)
  packet : PacketData (child a w) payload (u.update 0 (child a w).ptr)

theorem packet_of {c : Window} {xs : List ℤ} {u : Memory} (cab : 257 < c.ptr) (brkReg : u 1 = 257)
    (top : u 2 = c.hi) (brk : u 257 = (c.ptr+xs.length+1 : ℕ)) (room : c.ptr+xs.length+1 ≤ c.hi)
    (data : Stored u c.ptr ((xs.length : ℤ)::xs)) : PacketData c xs (u.update 0 c.ptr) := by
  have ne (x : ℕ) (hx : 257 ≤ x) : (u.update 0 c.ptr) x = u x := by
    rw [Finsupp.update_apply,if_neg (by omega)]
  refine ⟨by simp,?_,?_,?_,room,?_,?_⟩
  · rw [Finsupp.update_apply,if_neg (by decide)]; exact brkReg
  · rw [Finsupp.update_apply,if_neg (by decide)]; exact top
  · rw [ne 257 le_rfl]; exact brk
  · rw [ne _ (by omega)]; exact (stored_cons.mp data).1
  · intro i hi
    rw [ne _ (by omega)]
    have := (stored_cons.mp data).2 i hi
    rwa [show c.ptr+1+i = c.ptr+1+i from rfl] at this

theorem copy_reg_out {dst k x : ℕ} (hd : 257 ≤ dst) (hx : x < 16 ∨ (20 < x ∧ x < 256)) :
    x ∉ Leaf.Copy.writes dst k := by
  simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico]
  omega

theorem frame_regs {m u : Memory} {d : Finset ℕ} {e : Finset ℕ} (h : SameOutside d m u)
    (hd : ∀ x ∈ d, (3 ≤ x ∧ x < 257) ∨ x ∈ e) : SameOutside (Finset.Ico 3 257 ∪ e) m u :=
  h.mono (fun x hx => by
    rcases hd x hx with h|h
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr h)
    · exact Finset.mem_union_right _ h)

theorem round_path {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} {b : Candidate a.B} {m : Memory}
    (h : Head a w j b m) :
    ∃ u k, Steps w prepRound m u k ∧ k ≤ 8*len a+30 ∧ SameOutside (stageCells a w) m u ∧
      Staged a w (seeded a) u := by
  have above := w.above
  have room := Frame.gap_room (a := a) (w := w)
  have croom := fr.child_room
  have cab := (child a w).above
  have cle := fr.child_le
  have lge := len_ge a
  obtain ⟨hl,hn⟩ := input_reads h.input
  have g0 : gap a w = w.ptr+len a+1 := rfl
  have hlen : (seeded a).length = len a := rfl
  set C := (child a w).ptr with hC
  obtain ⟨s₁,f₁',v16,v17,v18,v93,v12,v13,vlink⟩ := round_head (w := w) (m := m) (P := w.ptr) (L := len a)
    (G := gap a w) (C := C) g0 above (by omega) (by omega) h.base hl h.slots.child
  have f₁ : SameOutside (Finset.Ico 3 257 ∪ {C-1}) m (evalBlock roundHead m) :=
    frame_regs f₁' (fun x hx => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      omega)
  have out₁ (x : ℕ) (hx : x < 3 ∨ 257 ≤ x) (ne : x ≠ C-1) : evalBlock roundHead m x = m x :=
    f₁ x (by simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega)
  have src : Stored (evalBlock roundHead m) w.ptr ((len a : ℤ)::seeded a) :=
    stored_keep h.input (fun i hi => out₁ _ (by omega) (by simp at hi; omega))
  have wid : ∀ z ∈ ((len a : ℤ)::seeded a), bits z ≤ (w.env 0).width := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact Merge.Rank.address_word w (by omega)
    · exact seeded_word fr.fit hz
  obtain ⟨u₂,cp₂,f₂,st₂⟩ := Leaf.Copy.path (w := w) (xs := (len a : ℤ)::seeded a)
    (m := evalBlock roundHead m) (src := w.ptr) (dst := C) above cab
    (by simp; omega) (by simp; omega) (Or.inr (by simp; omega))
    ⟨v16,v17,by simpa using v18⟩ src wid
  simp only [List.length_cons] at cp₂ f₂
  have k (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) := f₂ x (copy_reg_out (by omega) hx)
  have kP := f₂ w.ptr (copy_outside (by omega) (by omega) (Or.inl (by omega)))
  obtain ⟨s₃,f₃,v257,v7,v8⟩ := round_tail (w := w) (m := u₂) (P := w.ptr) (L := len a)
    (C := C) above (by omega) (by omega) ((k 0 (by omega)).trans ((out₁ 0 (by omega) (by omega)).trans h.base))
    (kP.trans ((out₁ w.ptr (by omega) (by omega)).trans hl)) ((k 93 (by omega)).trans v93)
    ((k 12 (by omega)).trans v12) ((k 13 (by omega)).trans v13)
    ((k 1 (by omega)).trans ((out₁ 1 (by omega) (by omega)).trans h.brk))
  have last (x : ℕ) (hx : x ≠ 95 ∧ x ≠ 257 ∧ x ≠ 7 ∧ x ≠ 8) : evalBlock roundTail u₂ x = u₂ x :=
    f₃ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  refine ⟨_,_,s₁.seq (cp₂.seq (s₃.seq (Steps.skip w _))),by omega,?_,?_⟩
  · refine (f₁.mono ?_).trans ((f₂.mono ?_).trans (f₃.mono ?_))
    · intro x hx
      simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at hx
      simp only [stageCells,Finset.mem_union,Finset.mem_Ico]; omega
    · intro x hx
      simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Ico] at hx
      simp only [stageCells,Finset.mem_union,Finset.mem_Ico]; omega
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      simp only [stageCells,Finset.mem_union,Finset.mem_Ico]; omega
  · refine ⟨?_,v7,v8,?_,?_,?_⟩
    · rw [last 0 (by omega),k 0 (by omega),out₁ 0 (by omega) (by omega)]; exact h.base
    · rw [last _ (by omega),f₂ _ (copy_outside (by omega) (by omega) (Or.inl (by omega)))]
      exact vlink
    · exact stored_keep h.input (fun i hi => by
        simp at hi
        rw [last _ (by omega),f₂ _ (copy_outside (by omega) (by omega) (Or.inl (by omega))),
          out₁ _ (by omega) (by omega)])
    · have data : Stored (evalBlock roundTail u₂) C (((seeded a).length : ℤ)::seeded a) := by
        refine stored_outside st₂ f₃ (fun i hi => ?_)
        simp only [List.length_cons] at hi
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      have top : evalBlock roundTail u₂ 2 = (child a w).hi := by
        rw [last 2 (by omega),k 2 (by omega),out₁ 2 (by omega) (by omega),h.top,child_hi]
      exact packet_of cab ((last 1 (by omega)).trans ((k 1 (by omega)).trans
          ((out₁ 1 (by omega) (by omega)).trans h.brk))) top
        (by rw [v257,hlen]) (by rw [child_hi,hlen]; omega) data

end LinftySVP.Layered.Main.Impl.Amplify

namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls

theorem update_length {a : Input} (b : Candidate a.B) (v : Vec a.n) :
    (Request.update b v : Request a .candidate).payload.length = 2*(a.n*a.n)+2+2*a.n*2 := by
  simp only [Request.payload,List.length_append,List.length_cons,List.length_nil,wordsB_len,
    wordsV_len]; ring

set_option maxHeartbeats 2400000 in
theorem upd_path {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} {b : Candidate a.B} {v : Vec a.n}
    (wb : ∀ z ∈ wordsV b.val, bits z ≤ payloadBits a) (wv : ∀ z ∈ wordsV v, bits z ≤ payloadBits a)
    {m : Memory} (base : m 0 = w.ptr) (input : Stored m w.ptr ((len a : ℤ)::seeded a))
    (slots : Slots a w j b m) (link : m ((child a w).ptr-1) = w.ptr)
    (ret : PacketData (child a w) (wordsV v) (m.update 0 (child a w).ptr)) :
    ∃ u k, Steps w prepUpdate m u k ∧ k ≤ 16*(a.n*a.n)+32*a.n+57 ∧
      SameOutside (stageCells a w) m u ∧ Staged a w (Request.update b v : Request a .candidate).payload u := by
  have above := w.above
  have room := Frame.gap_room (a := a) (w := w)
  have uroom := fr.update_room (b := b) (v := v)
  rw [update_length] at uroom
  have cab := (child a w).above
  have cle := fr.child_le
  have lge := len_ge a
  obtain ⟨hl,hn⟩ := input_reads input
  have g0 : gap a w = w.ptr+len a+1 := rfl
  have hlen : (seeded a).length = len a := rfl
  obtain ⟨brk,top,words⟩ := returned_regs ret
  set C := (child a w).ptr with hC
  -- head
  obtain ⟨s₁,f₁',v16,v17,v18,v92,v93,v41,v42,v12,v13,v14,v15⟩ := upd_head (w := w) (m := m)
    (P := w.ptr) (L := len a) (G := gap a w) (C := C) (n := a.n)
    ⟨g0,above,by omega,by omega,by omega,base,hl,hn,slots.child⟩ (by omega)
  have f₁ : SameOutside (Finset.Ico 3 257) m (evalBlock updHead m) :=
    (frame_regs (e := ∅) f₁' (fun x hx => by simp only [Finset.mem_insert,Finset.mem_singleton] at hx; omega)).mono
      (by simp)
  set u₁ := evalBlock updHead m
  have out₁ (x : ℕ) (hx : x < 3 ∨ 257 ≤ x) : u₁ x = m x :=
    f₁ x (by simp only [Finset.mem_Ico]; omega)
  -- move the returned words
  obtain ⟨u₂,c₂,f₂,st₂⟩ := Leaf.Copy.path (w := w) (xs := wordsV v) (m := u₁) (src := C+1)
    (dst := C+1+2+2*(a.n*a.n)+2*a.n) (by omega) (by omega) (by rw [wordsV_len]; omega) (by rw [wordsV_len]; omega)
    (Or.inr (by rw [wordsV_len]; omega)) ⟨v16,v17,by rw [wordsV_len]; exact v18⟩
    (stored_keep words (fun i _ => out₁ _ (by omega))) (fun z hz => payload_word fr.fit (wv z hz))
  rw [wordsV_len] at c₂ f₂
  have k₂ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) := f₂ x (copy_reg_out (by omega) hx)
  -- copy the basis
  obtain ⟨s₃,f₃,w16,w17,w18⟩ := upd_basis (w := w) (m := u₂) (P := w.ptr) (C := C) (k := 2*(a.n*a.n))
    ((k₂ 0 (by omega)).trans ((out₁ 0 (by omega)).trans base)) ((k₂ 13 (by omega)).trans v13)
    ((k₂ 14 (by omega)).trans v14) ((k₂ 93 (by omega)).trans v93) ((k₂ 41 (by omega)).trans v41)
    above (by omega) (by omega) (by omega)
  set u₃ := evalBlock updBasis u₂
  have out₃ (x : ℕ) (hx : x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18) : u₃ x = u₂ x :=
    f₃ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have basis := input_basis input
  have wB : ∀ z ∈ wordsB a.B, bits z ≤ (w.env 0).width := fun z hz =>
    seeded_word fr.fit (by rw [len_split]; exact List.mem_append_left _ hz)
  obtain ⟨u₄,c₄,f₄,st₄⟩ := Leaf.Copy.path (w := w) (xs := wordsB a.B) (m := u₃) (src := w.ptr+1)
    (dst := C+2) (by omega) (by omega) (by rw [wordsB_len]; omega) (by rw [wordsB_len]; omega)
    (Or.inr (by rw [wordsB_len]; omega)) ⟨w16,w17,by rw [wordsB_len,w18]; push_cast; ring⟩
    (stored_keep basis (fun i hi => by
      rw [wordsB_len] at hi
      rw [out₃ _ (by omega),f₂ _ (copy_outside (by omega) (by omega) (Or.inl (by omega))),
        out₁ _ (by omega)])) wB
  rw [wordsB_len] at c₄ f₄
  have k₄ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) := f₄ x (copy_reg_out (by omega) hx)
  have k₂₃ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) : u₄ x = u₁ x := by
    rw [k₄ x hx,out₃ x (by omega),k₂ x hx]
  -- copy the incumbent
  obtain ⟨s₅,f₅,x16,x17,x18⟩ := upd_best (w := w) (m := u₄) (G := gap a w) (C := C) (k := 2*(a.n*a.n)) (t := 2*a.n)
    ((k₂₃ 92 (by omega)).trans v92) ((k₂₃ 93 (by omega)).trans v93) ((k₂₃ 12 (by omega)).trans v12)
    ((k₂₃ 13 (by omega)).trans v13) ((k₂₃ 14 (by omega)).trans v14) ((k₂₃ 15 (by omega)).trans v15)
    ((k₂₃ 41 (by omega)).trans v41) ((k₂₃ 42 (by omega)).trans v42) (by omega) (by omega) (by omega)
    (by omega)
  set u₅ := evalBlock updBest u₄
  have out₅ (x : ℕ) (hx : x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18) : u₅ x = u₄ x :=
    f₅ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  have wbW : ∀ z ∈ wordsV b.val, bits z ≤ (w.env 0).width := fun z hz => payload_word fr.fit (wb z hz)
  obtain ⟨u₆,c₆,f₆,st₆⟩ := Leaf.Copy.path (w := w) (xs := wordsV b.val) (m := u₅) (src := gap a w+3)
    (dst := C+2+2*(a.n*a.n)+1) (by omega) (by omega) (by rw [wordsV_len]; omega) (by rw [wordsV_len]; omega)
    (Or.inr (by rw [wordsV_len]; omega)) ⟨x16,x17,by rw [wordsV_len]; exact x18⟩
    (stored_keep slots.best (fun i hi => by
      rw [wordsV_len] at hi
      rw [out₅ _ (by omega),f₄ _ (copy_outside (by omega) (by omega) (Or.inl (by omega))),
        out₃ _ (by omega),f₂ _ (copy_outside (by omega) (by omega) (Or.inl (by omega))),
        out₁ _ (by omega)])) wbW
  rw [wordsV_len] at c₆ f₆
  have k₆ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) : u₆ x = u₁ x := by
    rw [f₆ x (copy_reg_out (by omega) hx),out₅ x (by omega),k₂₃ x hx]
  -- header, tag and break
  obtain ⟨s₇,f₇,y0,y1,y257,y7,y8⟩ := upd_tail (w := w) (m := u₆) (C := C) (k := 2*(a.n*a.n)) (t := 2*a.n)
    ((k₆ 93 (by omega)).trans v93) ((k₆ 12 (by omega)).trans v12) ((k₆ 13 (by omega)).trans v13)
    ((k₆ 14 (by omega)).trans v14) ((k₆ 41 (by omega)).trans v41) ((k₆ 42 (by omega)).trans v42)
    ((k₆ 1 (by omega)).trans ((out₁ 1 (by omega)).trans brk)) cab (by omega)
  set u₇ := evalBlock updTail u₆
  have out₇ (x : ℕ) (hx : x ≠ 94 ∧ x ≠ 95 ∧ x ≠ 96 ∧ x ≠ 97 ∧ x ≠ C ∧ x ≠ C+1 ∧ x ≠ 257 ∧ x ≠ 7 ∧ x ≠ 8) :
      u₇ x = u₆ x := f₇ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  -- the window cells below the child are untouched
  have low (x : ℕ) (lo : 257 < x) (hx : x < C) : u₇ x = m x := by
    rw [out₇ x (by omega),f₆ x (copy_outside (by omega) (by omega) (Or.inl (by omega))),out₅ x (by omega),
      f₄ x (copy_outside (by omega) (by omega) (Or.inl (by omega))),out₃ x (by omega),
      f₂ x (copy_outside (by omega) (by omega) (Or.inl (by omega))),out₁ x (by omega)]
  refine ⟨u₇,_,s₁.seq (c₂.seq (s₃.seq (c₄.seq (s₅.seq (c₆.seq (s₇.seq (Steps.skip w _))))))),
    by omega,?_,?_⟩
  · refine (f₁.mono ?_).trans ((f₂.mono ?_).trans ((f₃.mono ?_).trans ((f₄.mono ?_).trans
      ((f₅.mono ?_).trans ((f₆.mono ?_).trans (f₇.mono ?_))))))
    all_goals
      intro x hx
      simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Ico] at hx
      simp only [stageCells,Finset.mem_union,Finset.mem_Ico]
      omega
  · have regs (x : ℕ) (hx : x < 3) : u₇ x = m x := by
      rw [out₇ x (by omega),k₆ x (by omega),out₁ x (by omega)]
    have dB : Stored u₇ (C+2) (wordsB a.B) := fun i hi => by
      have hi' := hi; rw [wordsB_len] at hi'
      rw [out₇ _ (by omega),f₆ _ (copy_outside (by omega) (by omega) (Or.inl (by omega))),out₅ _ (by omega)]
      exact st₄ i hi
    have db : Stored u₇ (C+2+2*(a.n*a.n)+1) (wordsV b.val) := fun i hi => by
      have hi' := hi; rw [wordsV_len] at hi'
      rw [out₇ _ (by omega)]
      exact st₆ i hi
    have dv : Stored u₇ (C+1+2+2*(a.n*a.n)+2*a.n) (wordsV v) := fun i hi => by
      have hi' := hi; rw [wordsV_len] at hi'
      rw [out₇ _ (by omega),f₆ _ (copy_outside (by omega) (by omega) (Or.inr (by omega))),out₅ _ (by omega),
        f₄ _ (copy_outside (by omega) (by omega) (Or.inr (by omega))),out₃ _ (by omega)]
      exact st₂ i hi
    have data : Stored u₇ C (((Request.update b v : Request a .candidate).payload.length : ℤ)::
        (Request.update b v : Request a .candidate).payload) := by
      rw [update_length]
      simp only [Request.payload]
      refine stored_cons.mpr ⟨by rw [y0],?_⟩
      refine stored_append.mpr ⟨stored_append.mpr ⟨stored_append.mpr
        ⟨stored_cons.mpr ⟨y1,fun i hi => by simp at hi⟩,?_⟩,?_⟩,?_⟩
      · convert dB using 1
      · convert db using 1; simp only [List.length_append,List.length_cons,List.length_nil,wordsB_len]; omega
      · convert dv using 1
        simp only [List.length_append,List.length_cons,List.length_nil,wordsB_len,wordsV_len]; omega
    refine ⟨(regs 0 (by omega)).trans base,y7,y8,(low _ (by omega) (by omega)).trans link,
      stored_keep input (fun i hi => low _ (by omega) (by simp at hi; omega)),?_⟩
    have top' : u₇ 2 = (child a w).hi := by rw [regs 2 (by omega),top,child_hi]
    exact packet_of cab ((regs 1 (by omega)).trans brk) top' (by rw [y257,update_length])
      (by rw [child_hi,update_length]; omega) data

end LinftySVP.Layered.Main.Impl.Amplify

namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls

theorem regs_frame {m u : Memory} {d : Finset ℕ} (h : SameOutside d m u)
    (hd : ∀ x ∈ d, 3 ≤ x ∧ x < 257) : SameOutside (Finset.Ico 3 257) m u :=
  h.mono (fun x hx => Finset.mem_Ico.mpr (hd x hx))

theorem ctl_eq : ctl = 256 := rfl

theorem end_path {a : Input} {w : Window} (fr : Frame a w) {j : ℕ} {b : Candidate a.B}
    (inc : incumbent a b) {m : Memory} (h : Head a w j b m) :
    ∃ u k, Steps w roundsEnd m u k ∧ k ≤ 16*a.n+21 ∧ SameOutside (footprint w) m u ∧
      PacketData w (wordsV b.val) u := by
  have above := w.above
  have room := Frame.gap_room (a := a) (w := w)
  have croom := fr.child_room
  have cle := fr.child_le
  have lge := len_ge a
  obtain ⟨hl,hn⟩ := input_reads h.input
  have g0 : gap a w = w.ptr+len a+1 := rfl
  obtain ⟨s₁,f₁',v16,v17,v18,v42,v13⟩ := end_head (w := w) (m := m) (P := w.ptr) (L := len a)
    (G := gap a w) (n := a.n) g0 above (by omega) (by omega) h.base hl hn
  have f₁ := regs_frame f₁' (by decide)
  have out₁ (x : ℕ) (hx : x < 3 ∨ 257 ≤ x) : evalBlock endHead m x = m x :=
    f₁ x (by simp only [Finset.mem_Ico]; omega)
  have wid : ∀ z ∈ wordsV b.val, bits z ≤ (w.env 0).width :=
    fun z hz => payload_word fr.fit (incumbent_bits a b inc z hz)
  obtain ⟨u₂,c₂,f₂,st₂⟩ := Leaf.Copy.path (w := w) (xs := wordsV b.val) (m := evalBlock endHead m)
    (src := gap a w+3) (dst := w.ptr+1) (by omega) (by omega) (by rw [wordsV_len]; omega)
    (by rw [wordsV_len]; omega) (Or.inl (by omega)) ⟨v16,v17,by rw [wordsV_len]; exact v18⟩
    (stored_keep h.slots.best (fun i _ => out₁ _ (by omega))) wid
  rw [wordsV_len] at c₂ f₂
  have k₂ (x : ℕ) (hx : x < 16 ∨ (20 < x ∧ x < 256)) := f₂ x (copy_reg_out (by omega) hx)
  obtain ⟨s₃,f₃,y0,y257⟩ := end_tail (w := w) (m := u₂) (P := w.ptr) (k := 2*a.n)
    ((k₂ 0 (by omega)).trans ((out₁ 0 (by omega)).trans h.base)) ((k₂ 42 (by omega)).trans v42)
    ((k₂ 13 (by omega)).trans v13) ((k₂ 1 (by omega)).trans ((out₁ 1 (by omega)).trans h.brk))
    above (by omega)
  have out₃ (x : ℕ) (hx : x ≠ w.ptr ∧ x ≠ 94 ∧ x ≠ 257) : evalBlock endTail u₂ x = u₂ x :=
    f₃ x (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  refine ⟨_,_,s₁.seq (c₂.seq (s₃.seq (Steps.skip w _))),by omega,?_,?_⟩
  · refine (f₁.mono ?_).trans ((f₂.mono ?_).trans (f₃.mono ?_))
    all_goals
      intro x hx
      simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Ico] at hx
      simp only [footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range]
      omega
  · have regs (x : ℕ) (hx : x < 3) : evalBlock endTail u₂ x = m x := by
      rw [out₃ x (by omega),k₂ x (by omega),out₁ x (by omega)]
    refine ⟨(regs 0 (by omega)).trans h.base,(regs 1 (by omega)).trans h.brk,
      (regs 2 (by omega)).trans h.top,by rw [y257,wordsV_len],by rw [wordsV_len]; omega,
      by rw [y0,wordsV_len],fun i hi => ?_⟩
    have hi' := hi; rw [wordsV_len] at hi'
    rw [out₃ _ (by omega)]
    exact st₂ i hi

end LinftySVP.Layered.Main.Impl.Amplify
