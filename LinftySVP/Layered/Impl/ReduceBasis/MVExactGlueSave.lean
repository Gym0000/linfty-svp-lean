import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueWindow
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveCounters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open private BasisCopy.setupRun from LinftySVP.Layered.Impl.ReduceBasis.MVBasisCopy

/-- Run the unchanged rank-packet copy, including both register blocks. -/
theorem glueBasisCopy {m d} (B : Mat m d) (p q : ℕ) (hp : 257<p) (hq : 257<q)
    (sep : q≤p ∨ p+BasisCopy.size m d≤q) (w : Window)
    (src : p+2*(m*d)<w.hi) (dst : q+2*(m*d)<w.hi) (dims : m+2*d<w.hi)
    (words : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    WindowRun w BasisCopy.code (BasisCopy.Input B p q) (BasisCopy.Output B q) := by
  apply gluePost (BasisCopy.run B p q hp hq sep)
  intro u pre
  have head := Steps.block (w := w) (m := u) BasisCopy.setup (by
    simp [BasisCopy.setup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,pre.rows,pre.rank,pre.stride,pre.dst]
    window_close)
  obtain ⟨b,go⟩ := BasisCopy.setupRun B p q hp hq sep
  obtain ⟨v,_,same,_,_,copy,_,rank⟩ := go b.window b.fits_window u pre
  obtain rfl := uniqueMemory same head
  obtain ⟨z,j,mid,_,fr,_⟩ := Kern.copyCodeP' w (SlideWire.word B) p q (by omega) hp src.le dst.le words _ copy
  have dreg : z 252=(d:ℤ) := (fr _ (by
    simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)).trans rank
  have dest : z 166=(q:ℤ) := (fr _ (by
    simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)).trans copy.dest
  have last := Steps.block (w := w) (m := z) BasisCopy.finish (by
    simp [BasisCopy.finish,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,dreg,dest]
    window_close)
  exact ⟨_,_,head.seq (mid.seq last)⟩

private theorem saveSafe {m d c up fp dir n} {w : Window} (B : Mat m d) (s : Run (Change d))
    (room : Mapped.Room c up fp m d) (endAt : Mapped.preparedBase fp d < w.hi)
    (wi : (width B).size ≤ (w.env 0).width)
    (cash : s.localOps.size ≤ (w.env 0).width) (peak : s.peak.size ≤ (w.env 0).width)
    (work : s.work.size ≤ (w.env 0).width) (u : Memory) (h : Mapped.Input B s c up fp dir n u) :
    safeBlock w Mapped.saveOps u := by
  have hu := room.uHigh
  have sep := room.changeEnd
  change fp+2+3*d < w.hi at endAt
  have base : ((fp:ℤ)+1).toNat=fp+1 := by omega
  have away (r : ℕ) (h : r≤255) : (r=fp) = False := eq_false (by omega)
  have next (r : ℕ) (h : r≤255) : (r=fp+1) = False := eq_false (by omega)
  have loc : u 216=(s.localOps : ℤ) := h.cash.1
  have pk : u 217=(s.peak : ℤ) := h.cash.2
  have addr : w.hi.size ≤ (w.env 0).width := by
    change _ ≤ w.width+(max w.hi 0).size+2
    rw [Nat.max_zero]; omega
  simp (disch := decide) [Mapped.saveOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
    Op.eval,memoryAddresses,operands,Finsupp.update_apply,h.framePtr,h.dim,h.widthB,h.changePtr,
    h.work,loc,pk,base,away,next]
  have b0 := (Kern.bits_le (z := 0) (by decide) (by omega) addr)
  have b1 := (Kern.bits_le (z := 1) (by decide) (by omega) addr)
  have b2 := (Kern.bits_le (z := 2) (by decide) (by omega) addr)
  have b3 := (Kern.bits_le (z := 3) (by decide) (by omega) addr)
  have a₁ := Top.abBelow (w := w) (x := fp) (by omega)
  have a₂ := Top.abBelow (w := w) (x := up) (by omega)
  have a₃ := Top.abBelow (w := w) (x := d) (by omega)
  have f₁ := Kern.bits_le (z := (fp:ℤ)+1) (by omega) (by omega) addr
  have f₂ := Kern.bits_le (z := 3*(d:ℤ)) (by omega) (by omega) addr
  have f₃ := Kern.bits_le (z := 3*(d:ℤ)+fp) (by omega) (by omega) addr
  change addressBits (width B) ≤ _ at wi
  change addressBits s.work ≤ _ at work
  change addressBits s.localOps ≤ _ at cash
  change addressBits s.peak ≤ _ at peak
  clear h base away next loc pk
  omega

/-- Save the mapped frame, copy the actual transformed plane, and recreate the rank seed. -/
theorem glueSaveAt {m d c up fp dir n} {w : Window} (B : Mat m d) (s : Run (Change d))
    (room : Mapped.Room c up fp m d) (endAt : Mapped.preparedBase fp d+2*(m*d)<w.hi)
    (dims : m+2*d<w.hi) (wi : (width B).size ≤ (w.env 0).width)
    (cash : s.localOps.size ≤ (w.env 0).width) (peak : s.peak.size ≤ (w.env 0).width)
    (work : s.work.size ≤ (w.env 0).width)
    (words : ∀ i, bits (SlideWire.word (applyChange B s.out) i) ≤ (w.env 0).width) :
    WindowRun w tailFront (Mapped.Input B s c up fp dir n) (PreparedInput B s fp up dir n) := by
  apply gluePost (tail_front_uniform B s room)
  intro u h
  let t := Mapped.preparedBase fp d
  have ht : fp+2+3*d=t := rfl
  have hc := room.cHigh
  have ce := room.basisEnd
  obtain ⟨z,k,body,out⟩ := glueBasisCopy (applyChange B s.out) c t hc (by omega)
    (Or.inr (show c+2*(m*d)≤t by omega)) w (by omega) (endAt) dims words _ ((Mapped.save_path B s room h).2.2.2)
  have ar : (m:ℤ)*((d:ℤ)+d)=((2*(m*d):ℕ):ℤ) := by push_cast; ring
  have last := Steps.block (w := w) (m := z) Mapped.rankOps (by
    simp [Mapped.rankOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,out.rows,out.rank,out.src,ar]
    window_close)
  exact ⟨_,_,(Steps.block _ (saveSafe B s room (by omega) wi cash peak work u h)).seq (body.seq last)⟩

theorem glueSave {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {w : Window} (fit : (reserveStar.budget p B).fits w) :
    let l := visitExit p B d (reserveTop p B)
    let s := conditioner B
    WindowRun w tailFront (Mapped.Input B s l.cursor (p+2*m*d+96) (exitFrame l m d) l.directory s.calls.length)
      (PreparedInput B s (exitFrame l m d) (p+2*m*d+96) l.directory s.calls.length) := by
  intro l s
  have room := exact_inputs_room (p+2*m*d) l.cursor m d (by omega) (visit_separation p B (reserveTop p B))
  have top : exitFrame l m d + reserveSlice m d (width B) ≤ w.hi := (reserve_exit_room p B ad hp).trans fit.1
  have localRoom := reserve_local_cells m d (width B)
  have small : 3+3*d+2*(m*d)+m+2*d ≤ 1024*(m+d+2)^4 := by ring_nf; omega
  have wide : reserveWords m d (width B) ≤ (w.env 0).width := by
    have v : reserveWords m d (width B)+_+2 ≤ _ := fit.2
    omega
  obtain ⟨work,ops,peak⟩ := reserve_prefix_counters B ad d le_rfl
  have bW : width B+2 ≤ reserveWords m d (width B) :=
    Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have mapped := (reserve_prefix_width B ad d).trans
    (Nat.mul_le_mul_right (width B+2) (Nat.pow_le_pow_right (by omega) (by decide : 16≤304)))
  apply glueSaveAt B s room (by change exitFrame l m d+2+3*d+2*(m*d)<w.hi; omega) (by omega)
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)) (ops.trans wide) (peak.trans wide) (work.trans wide)
  apply Kern.wordBits' _ _
  intro i j
  have entry := C5.Widths.entry_of_width (applyChange B s.out) (W := (w.env 0).width) (by
    change width (applyChange B (conditionPrefix B d).out) ≤ _; unfold reserveWords at wide; omega) i j
  exact ⟨entry.num,entry.den⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
