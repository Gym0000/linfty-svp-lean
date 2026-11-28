import LinftySVP.Layered.Impl.Basic.Start

/-! The complete start path of the basic loop, including the initial incumbent
copy and the preserved caller packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit
open Leaf.Copy (Stored)

open private tail_a tail_d tail_b tail_c from LinftySVP.Layered.Impl.Basic.Start


private def startTail : Text :=
  .seq (block tailA) (.seq (block tailD) (.seq (block tailB) (.seq (block tailC) Leaf.Copy.code)))

set_option maxHeartbeats 500000 in
/-- The tail fills the spill header and copies the incumbent from the end of
the parent packet. The only writes are to scratch registers and the spill. -/
private theorem start_tail {w : Window} {m : Memory} {n q count len child : ℕ} {iw : List ℤ}
    (square : n*n = q) (lenEq : len = 6+2*q+2*count+iw.length)
    (wordLen : iw.length = 2*n) (room : w.ptr+len+1+5+iw.length ≤ w.hi)
    (childHi : child ≤ w.hi) (base : m 0 = w.ptr) (head : m w.ptr = len)
    (dim : m (w.ptr+1) = n) (countMem : m (w.ptr+1+(q+q)+5) = count) (childMem : m 64 = child)
    (data : Stored m (w.ptr+1+(q+q)+5+1+count+count) iw)
    (width : ∀ z ∈ iw, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w startTail m u (5+(8+(10+(5+(8*iw.length+4))))) ∧
      SameOutside (Finset.Ico 3 257 ∪ Finset.Ico (w.ptr+len+1) (w.ptr+len+1+5+iw.length)) m u ∧
      Stored u (w.ptr+len+1)
        ([(child : ℤ),(count : ℤ),(w.ptr+1+(q+q)+5+1 : ℕ),0,0] ++ iw) ∧
      u 4 = count := by
  have above := w.above
  set sv := w.ptr+len+1 with svEq
  set cnt := w.ptr+1+(q+q)+5 with cntEq
  obtain ⟨sa,fa,a0,a10,a12⟩ := tail_a (m := m) above (by omega) childHi base head childMem
  let va := evalBlock tailA m
  have ka (i : ℕ) (h : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ sv) : va i = m i :=
    fa i (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h)
  obtain ⟨sd,fd,d22,d24,d26⟩ := tail_d (w := w) (m := va) (q := q)
    square above (by omega) (by omega) ((ka 0 (by omega)).trans base) a10
    ((ka _ (by omega)).trans dim) ((ka cnt (by omega)).trans countMem)
  let vd := evalBlock tailD va
  have kd (i : ℕ) (h : i < 21 ∨ 26 < i) : vd i = va i :=
    fd i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨sb,fb,b1,b2,b3,b4,b27,b28,b29⟩ := tail_b (w := w) (m := vd) (sv := sv) (c6 := cnt)
    (by omega) (by omega) (by omega) (by omega) ((kd 12 (by omega)).trans a12)
    ((kd 10 (by omega)).trans a10) d24 d26
  let vb := evalBlock tailB vd
  have kb (i : ℕ) (reg : i < 27 ∨ 29 < i) (spill : i ≤ sv ∨ sv+4 < i) : vb i = vd i :=
    fb i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨sc,fc,c4,c16,c17,c18⟩ := tail_c (w := w) (m := vb) (sv := sv) (c7 := cnt+1)
    (len := count) (n := n) (by omega) (by omega) (by omega) (by omega)
    ((kb 26 (by omega) (by omega)).trans d26) b29 b27 b28
    (by rw [kb 10 (by omega) (by omega), kd 10 (by omega)]; exact a10)
    ((kb 22 (by omega) (by omega)).trans d22)
  let vc := evalBlock tailC vb
  have kc (i : ℕ) (h : 20 < i) : vc i = vb i :=
    fc i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have source : Stored vc (cnt+1+count+count) iw := by
    refine stored_keep (m := m) data ?_
    intro i lo hi
    rw [kc i (by omega), kb i (by omega) (by omega), kd i (by omega), ka i (by omega)]
  obtain ⟨u,copy,copyFrame,copied⟩ := Leaf.Copy.path (xs := iw) (m := vc)
    (src := cnt+1+count+count) (dst := sv+5)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    ⟨c16,c17,by rw [c18,wordLen]; omega⟩ source width
  have copyRegs : Leaf.Copy.bankWrites ⊆ Finset.Ico 3 257 := by decide
  have keep (i : ℕ) (lo : sv ≤ i) (hi : i < sv+5) : u i = vb i := by
    have outside : ¬ i < 257 := by omega
    have out : i ∉ Leaf.Copy.bankWrites := fun h => outside (Finset.mem_Ico.mp (copyRegs h)).2
    rw [copyFrame i (Leaf.Copy.reg_outside out hi), kc i (by omega)]
  have pointer : u sv = (child : ℤ) := by
    rw [keep sv le_rfl (by omega), kb sv (by omega) (by omega), kd sv (by omega)]
    exact a0
  have spill : Stored u sv ([(child : ℤ),(count : ℤ),(cnt+1 : ℕ),0,0] ++ iw) :=
    stored_cons.mpr ⟨pointer,
      stored_cons.mpr ⟨(keep (sv+1) (by omega) (by omega)).trans b1,
      stored_cons.mpr ⟨(keep (sv+2) (by omega) (by omega)).trans b2,
      stored_cons.mpr ⟨(keep (sv+3) (by omega) (by omega)).trans b3,
      stored_cons.mpr ⟨(keep (sv+4) (by omega) (by omega)).trans b4,copied⟩⟩⟩⟩⟩
  have copyWrites : Leaf.Copy.writes (sv+5) iw.length ⊆
      Finset.Ico 3 257 ∪ Finset.Ico sv (sv+5+iw.length) := by
    intro i hi
    rcases Finset.mem_union.mp hi with regs | dst
    · exact Finset.mem_union_left _ (copyRegs regs)
    · have bounds := Finset.mem_Ico.mp dst
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨(Nat.le_add_right sv 5).trans bounds.1, bounds.2⟩)
  refine ⟨u, sa.seq (sd.seq (sb.seq (sc.seq copy))), ?_, spill, ?_⟩
  · refine (fa.mono ?_).trans ((fd.mono ?_).trans ((fb.mono ?_).trans
      ((fc.mono ?_).trans (copyFrame.mono copyWrites))))
    all_goals
      intro i hi
      clear * - hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
  · exact (copyFrame 4 (Leaf.Copy.reg_outside (by decide) (by omega))).trans c4

/-- Enter the scale loop with its spill header and initial incumbent. -/
theorem start_path {a : Input} {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (m : Memory) (pd : PacketData w (seeded a) m) :
    ∃ u j, Steps w scalesStart m u j ∧ j ≤ startCost a ∧ SameOutside (footprint w) m u ∧
      Home a w (kid a w) (grid a).length (wordsV (initial a.B a.valid).val) [] u ∧
      u 4 = ((grid a).length : ℤ) := by
  have above := w.above
  have big : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n+20)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  have cp := (kid_geometry a w).ptr
  have pr := page_room a
  have stored : Stored m w.ptr (((seeded a).length : ℤ) :: seeded a) :=
    stored_cons.mpr ⟨pd.head,fun i hi => pd.word i hi⟩
  have sd := seededAt stored
  obtain ⟨q,sq⟩ : ∃ q, a.n*a.n = q := ⟨_,rfl⟩
  have count : m (w.ptr+1+(q+q)+5) = (grid a).length := by
    rw [show w.ptr+1+(q+q)+5 = w.ptr+2*(a.n*a.n)+6 by rw [sq]; omega]
    exact sd.count
  have init := sd.start
  rw [sq, show w.ptr+2*q+7+2*(grid a).length =
    w.ptr+1+(q+q)+5+1+(grid a).length+(grid a).length by omega] at init
  have wl := wordsV_length (initial a.B a.valid).val
  have width : ∀ z ∈ wordsV (initial a.B a.valid).val, bits z ≤ (w.env 0).width := fun z hz =>
    (incumbent_bits a _ le_rfl z hz).trans ((payload_fits_word a).trans
      (fit.2.trans (by simp [Window.env]; omega)))
  generalize wordsV (initial a.B a.valid).val = iw at init wl width ⊢
  have hl := seeded_length' a
  rw [sq] at hl
  obtain ⟨v,k,compute,ck,frame,v64⟩ := start_compute fit pd
  have keep (i : ℕ) (hi : i < 3 ∨ 257 ≤ i) : v i = m i :=
    frame i (by simp only [Finset.mem_Ico]; omega)
  have input : Stored v (w.ptr+1+(q+q)+5+1+(grid a).length+(grid a).length) iw := by
    refine stored_keep (m := m) init ?_
    intro i lo _
    exact keep i (Or.inr (by omega))
  obtain ⟨u,tail,tailFrame,saved,guard⟩ := start_tail (n := a.n) (iw := iw)
    sq (by omega) wl (by omega) (by omega) ((keep 0 (by omega)).trans pd.base)
    ((keep w.ptr (by omega)).trans pd.head) ((keep (w.ptr+1) (by omega)).trans sd.dim)
    ((keep (w.ptr+1+(q+q)+5) (by omega)).trans count) v64 input width
  have same := (frame.mono Finset.subset_union_left).trans tailFrame
  have reg (r : ℕ) (hr : r < 3) : u r = m r :=
    same r (by simp only [Finset.mem_union, Finset.mem_Ico]; omega)
  refine ⟨u, _, compute.seq tail, ?_, same.mono ?_,
    ⟨(reg 0 (by omega)).trans pd.base, (reg 1 (by omega)).trans pd.brkReg,
      (reg 2 (by omega)).trans pd.top, ?_, ?_⟩, guard⟩
  · unfold startCost
    omega
  · intro i hi
    simp only [Finset.mem_union, Finset.mem_Ico] at hi
    simp only [footprint, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  · refine stored_keep stored ?_
    intro i lo hi
    simp only [List.length_cons] at hi
    exact same i (by simp only [Finset.mem_union, Finset.mem_Ico]; omega)
  · have scaleAddress : scalePtr a w (grid a).length = w.ptr+1+(q+q)+5+1 := by
      unfold scalePtr
      rw [Nat.sub_self, Nat.mul_assoc, sq]
      omega
    simpa only [savedWords, List.length_nil, List.append_nil, Nat.cast_zero, scaleAddress] using saved

end LinftySVP.Layered.Main.Impl.Basic
