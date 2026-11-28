import LinftySVP.Layered.Enumeration.Impl.Collect.CoordinateStart

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open scoped Classical Matrix
open private
  Candidate.memberBudget Candidate.IntegerPreimage.core_paid Candidate.IntegerPreimage.coreFee
  Candidate.IntegerPreimage.KernelRegs Candidate.IntegerPreimage.KernelRegs.mk
  Candidate.IntegerPreimage.KernelRegs.matrix Candidate.IntegerPreimage.KernelRegs.vector
  Candidate.IntegerPreimage.KernelRegs.gram Candidate.IntegerPreimage.KernelRegs.normal
  Candidate.IntegerPreimage.KernelRegs.adj Candidate.IntegerPreimage.KernelRegs.product
  Candidate.IntegerPreimage.KernelRegs.square
  Candidate.IntegerPreimage.areaEnd Candidate.IntegerPreimage.entryEnd
  Candidate.IntegerPreimage.workspace_capacity Candidate.IntegerPreimage.denWidth
  Candidate.IntegerPreimage.clearedWidth Candidate.IntegerPreimage.gramWidth
  Candidate.IntegerPreimage.adjWidth Candidate.IntegerPreimage.arithmeticWidth
  Candidate.IntegerPreimage.kernel_word_room
  Candidate.IntegerPreimage.normalizationCells Candidate.IntegerPreimage.denCells
  Candidate.IntegerPreimage.scaleCells Candidate.IntegerPreimage.scaleScratch
  Candidate.IntegerPreimage.fullKernelCells Candidate.IntegerPreimage.fullKernel_footprint
  Candidate.IntegerPreimage.normalized_reads Candidate.IntegerPreimage.normalization_magnitude
  Candidate.IntegerPreimage.integralMatrix Candidate.IntegerPreimage.integralRhs
  Candidate.IntegerPreimage.integral_matrix_det
  from LinftySVP.Layered.Impl.Candidate

theorem packet_stable {w : Window} {xs : List ℤ} {m u : Memory} {d : Finset ℕ}
    (packet : PacketData w xs m) (same : SameOutside d m u)
    (outside : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 257 ∨
        w.ptr ≤ i ∧ i < w.ptr+xs.length+1 → i ∉ d) : PacketData w xs u :=
  ⟨(same 0 (outside 0 (by omega))).trans packet.base,
    (same 1 (outside 1 (by omega))).trans packet.brkReg,
    (same 2 (outside 2 (by omega))).trans packet.top,
    (same 257 (outside 257 (by omega))).trans packet.brk,packet.room,
    (same _ (outside _ (by omega))).trans packet.head,
    fun i hi => (same _ (outside _ (by omega))).trans (packet.word i hi)⟩

theorem coordinateRegs_stable {a : Input} {w : Window} {m u : Memory} {d : Finset ℕ}
    (regs : CoordinateRegs a w m) (same : SameOutside d m u)
    (outside : ∀ i, i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 39 → i ∉ d) :
    CoordinateRegs a w u :=
  ⟨(same _ (outside 4 (by decide))).trans regs.one,(same _ (outside 5 (by decide))).trans regs.zero,
    (same _ (outside 6 (by decide))).trans regs.two,(same _ (outside 7 (by decide))).trans regs.dim,
    (same _ (outside 39 (by decide))).trans regs.proposed⟩

theorem kernel_width (p : Prices) (a : Input) :
    2*Candidate.IntegerPreimage.arithmeticWidth a+a.n+1 ≤ ((p.window a).env 0).width :=
  Candidate.IntegerPreimage.kernel_word_room a (Image.windowBounds p a).2

private theorem clear_width (p : Prices) (a : Input) :
    payloadBits a+Candidate.IntegerPreimage.denWidth a+1 ≤ ((p.window a).env 0).width := by
  have h := kernel_width p a
  have g : Candidate.IntegerPreimage.clearedWidth a ≤ Candidate.IntegerPreimage.gramWidth a := by
    unfold Candidate.IntegerPreimage.gramWidth; omega
  have ad : Candidate.IntegerPreimage.gramWidth a ≤ Candidate.IntegerPreimage.adjWidth
      (Candidate.IntegerPreimage.gramWidth a) a.n := by unfold Candidate.IntegerPreimage.adjWidth; omega
  have htu : Candidate.IntegerPreimage.clearedWidth a ≤ Candidate.IntegerPreimage.arithmeticWidth a :=
    g.trans (ad.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < a.n+2)))
  change Candidate.IntegerPreimage.clearedWidth a+1 ≤ _
  change 2*Candidate.IntegerPreimage.arithmeticWidth a+a.n+1 ≤ _ at h; omega

def CoordinatePreimage (a : Input) (w : Window) (x : Vec a.n) (m : Memory) : Prop :=
  PreimageWords (Candidate.IntegerPreimage.integralMatrix a x) (Candidate.IntegerPreimage.integralRhs a x)
    a.valid.1 (Candidate.IntegerPreimage.entryEnd w (coordinatePayload a x))
    (Candidate.IntegerPreimage.arithmeticWidth a) m ∧
  m 41 = (if x ∈ lattice a.B then 1 else 0)

theorem preimage_path {p : Prices} {a : Input} {w : Window} {x : Vec a.n} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (fit : sized w a 2 (coordinatePayload a x))
    (pkt : PacketData w (coordinatePayload a x) m) (regs : CoordinateRegs a w m)
    (width : WordBound a (wordsV x)) :
    Path (p.window a) (footprint w) preimage m (Candidate.memberBudget a+1)
      (fun u => PacketData w (coordinatePayload a x) u ∧ CoordinatePreimage a w x u ∧ u 6 = 2) := by
  let b := Candidate.IntegerPreimage.entryEnd w (coordinatePayload a x)
  have top := globalHi p a hi; have above := w.above
  have cap := Candidate.IntegerPreimage.workspace_capacity a fit
  have addr : w.ptr ≤ b := by unfold b Candidate.IntegerPreimage.entryEnd; omega
  obtain ⟨t,k,layout,hk,ft,atT⟩ := coordinateLayout_path (p := p) hi pkt regs fit
  have tp := packet_stable pkt ft (by intro i h; simp; omega)
  have tr := coordinateRegs_stable regs ft (by intro i h; simp; omega)
  obtain ⟨u,j,normalize,hj,fu,out⟩ := normalize_coordinates tp tr top fit atT.raw
    (Candidate.IntegerPreimage.KernelRegs.square atT.kernel) (Candidate.IntegerPreimage.KernelRegs.matrix atT.kernel)
    (Candidate.IntegerPreimage.KernelRegs.vector atT.kernel) atT.den width (clear_width p a)
  have keep (i : ℕ) (small : i ≤ 50) (h : i ≠ 49) : u i = t i :=
    fu i (by simp [Candidate.IntegerPreimage.normalizationCells,Candidate.IntegerPreimage.denCells,
      Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch]; omega)
  have ready : Candidate.IntegerPreimage.KernelRegs a.n b u :=
    Candidate.IntegerPreimage.KernelRegs.mk ((keep 4 (by decide) (by decide)).trans tr.one)
      ((keep 5 (by decide) (by decide)).trans tr.zero) ((keep 7 (by decide) (by decide)).trans tr.dim)
      ((keep 43 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.matrix atT.kernel))
      ((keep 44 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.vector atT.kernel))
      ((keep 45 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.gram atT.kernel))
      ((keep 46 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.normal atT.kernel))
      ((keep 47 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.adj atT.kernel))
      ((keep 48 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.product atT.kernel))
      ((keep 50 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.square atT.kernel))
  obtain ⟨mat,vec⟩ := Candidate.IntegerPreimage.normalized_reads a x u b out.1 out.2
  obtain ⟨matWidth,vecWidth⟩ := Candidate.IntegerPreimage.normalization_magnitude a x width
  obtain ⟨v,l,solve,hl,fv,words⟩ := solve_readback _ _ a.valid.1
    (Candidate.IntegerPreimage.integral_matrix_det a x) (by omega) (cap.trans top) ready mat vec
    matWidth vecWidth (kernel_width p a)
  have sub₁ : ({42,43,44,45,46,47,48,49,50,51}:Finset ℕ) ⊆ Candidate.IntegerPreimage.fullKernelCells b a.n := by
    intro i h; simp [Candidate.IntegerPreimage.fullKernelCells] at h ⊢; omega
  have sub₂ : Candidate.IntegerPreimage.normalizationCells b a.n ⊆ Candidate.IntegerPreimage.fullKernelCells b a.n := by
    intro i h; simp [Candidate.IntegerPreimage.normalizationCells,Candidate.IntegerPreimage.denCells,
      Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch,
      Candidate.IntegerPreimage.fullKernelCells,Candidate.IntegerPreimage.areaEnd] at h ⊢; omega
  have same := (ft.mono sub₁).trans ((fu.mono sub₂).trans fv)
  have bound := Candidate.IntegerPreimage.core_paid a
  unfold Candidate.IntegerPreimage.coreFee at bound
  have flag : v 41 = (if x ∈ lattice a.B then 1 else 0) := by
    have law := Candidate.IntegerPreimage.remainders_iff a x
    by_cases h : x ∈ lattice a.B
    · simpa only [if_pos h, if_pos (law.mpr h)] using words.tag
    · simpa only [if_neg h, if_neg (law.not.mpr h)] using words.tag
  exact ⟨v,(k+j)+l,(layout.seq normalize).seq solve,by omega,
    same.mono (Candidate.IntegerPreimage.fullKernel_footprint addr cap),
    packet_stable pkt same (by intro i h; simp [Candidate.IntegerPreimage.fullKernelCells]; have : b = w.ptr+(coordinatePayload a x).length+1 := rfl; omega),
    ⟨words,flag⟩,
    (same _ (by simp [Candidate.IntegerPreimage.fullKernelCells,Candidate.IntegerPreimage.entryEnd,b]; omega)).trans regs.two⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
