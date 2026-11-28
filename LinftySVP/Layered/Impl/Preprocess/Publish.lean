import LinftySVP.Layered.Impl.Preprocess.Basis

/-! Publish the parent result with the original parent pointer and break cell. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess
open Algorithm Structured Model Kit

private def publishOps : Ops := [.store 0 27,.add 29 0 9,.store 29 28,.add 29 29 27,.store 1 29]

private theorem publish_run {w : Window} {m : Memory} {tag : ℤ} (tail : List ℤ)
    (base : m 0 = w.ptr) (br : m 1 = 257) (top : m 2 = w.hi) (one : m 9 = 1)
    (length : m 27 = (tail.length+1 : ℕ)) (signed : m 28 = tag)
    (cap : w.ptr+2+tail.length ≤ w.hi) (width : bits tag ≤ (w.env 0).width)
    (data : Read m (w.ptr+2) tail) :
    let u := evalBlock publishOps m
    Steps w (block publishOps) m u 5 ∧ SameOutside (footprint w) m u ∧ PacketData w (tag::tail) u := by
  let b := w.ptr
  let len := tail.length+1
  have above : 257 < b := w.above
  have base' : m 0 = b := base
  have len' : m 27 = len := length
  have a0 : b < w.hi := by omega
  have a1 : b+1 < w.hi := by omega
  have wb : addressBits b ≤ (w.env 0).width := addrWord w a0.le
  have wprev : addressBits (b+1) ≤ (w.env 0).width := addrWord w a1.le
  have wl : addressBits len ≤ (w.env 0).width := addrWord w (by omega)
  have wn : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have wend : addressBits (b+1+len) ≤ (w.env 0).width := addrWord w (by omega)
  have wr : bits 257 ≤ (w.env 0).width := addrWord w (a := 257) (by omega)
  have inc : (b : ℤ)+1 = ((b+1 : ℕ) : ℤ) := by omega
  have add : (((b+1 : ℕ) : ℤ)+(len : ℤ)) = ((b+1+len : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have far (j : ℕ) (lo : j≤257) : j ≠ b := by omega
  have far' (j : ℕ) (lo : j≤257) : j ≠ b+1 := by omega
  have away (j : ℕ) (lo : j≤257) : b ≠ j := by omega
  have away' (j : ℕ) (lo : j≤257) : b+1 ≠ j := by omega
  have safe : safeBlock w publishOps m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,publishOps,safeBlock,safeOp,
      Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
      base',len',signed,br,one,inc,add,far,far',away,away',wb,wprev,wl,wend,wn,wr,width] <;> omega
  let u := evalBlock publishOps m
  let cells : Finset ℕ := {29,257,b,b+1}
  have wrs : writesIn cells publishOps m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,publishOps,cells,writesIn,
      Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,base',len',one,br,inc,add,far,far',away,away']
  have h : SameOutside cells m u := evalBlock_frame wrs
  have hc : cells ⊆ footprint w := by
    intro i hi
    simp only [cells,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact bank_owned _ (by decide)
    · exact bank_owned _ (by decide)
    · exact cell_owned _ le_rfl a0
    · exact cell_owned _ (by omega) a1
  have b0 : u 0 = b := (h _ (by simp [cells,far,far',away,away'])).trans base'
  have b1 : u 1 = 257 := (h _ (by simp [cells,far,far',away,away'])).trans br
  have b2 : u 2 = w.hi := (h _ (by simp [cells,far,far',away,away'])).trans top
  have out : u b = len ∧ u (b+1) = tag ∧ u 257 = (b+1+len : ℕ) := by
    refine ⟨?_,?_,?_⟩
    all_goals
      simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,u,publishOps,evalBlock,
        Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base',len',one,signed,br,inc,add,far,far',away,away']
  have out' : Read u (b+1) (tag::tail) := read_cons.mpr ⟨out.2.1,data.congr (fun i hi =>
    h _ (by simp [cells]; omega))⟩
  exact ⟨Steps.block _ safe,h.mono hc,
    ⟨b0,b1,b2,by have eq := out.2.2; simpa [b,len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eq,
      by simpa [b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cap,out.1,out'⟩⟩

private def errorOps : Ops := [.const 9 1,.const 27 1,.const 28 (-2)]
def basisError : Text := .seq (block errorOps) (block publishOps)

theorem error_run {w : Window} {m : Memory} (base : m 0 = w.ptr) (br : m 1 = 257)
    (top : m 2 = w.hi) (cap : w.ptr+2 ≤ w.hi) :
    ∃ u, Steps w basisError m u 8 ∧ SameOutside (footprint w) m u ∧ PacketData w [-2] u := by
  have h := w.above
  have wn : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have wm : bits (-2 : ℤ) ≤ (w.env 0).width := (addrWord w (a := 2) (by omega) : _)
  have safe : safeBlock w errorOps m := by
    simp [errorOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,wn,wm]
    omega
  let t := evalBlock errorOps m
  have same : SameOutside {9,27,28} m t := evalBlock_frame (by
    simp [errorOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  obtain ⟨path,endFrame,out⟩ := publish_run [] ((same 0 (by decide)).trans base)
    ((same 1 (by decide)).trans br) ((same 2 (by decide)).trans top)
    (by simp [t,errorOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
    (by simp [t,errorOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
    (show t 28 = -2 by simp [t,errorOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
    (by simpa using cap) wm (by (intro i hi; simp at hi))
  have own : ({9,27,28} : Finset ℕ) ⊆ footprint w := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact bank_owned _ (by rcases hi with rfl|rfl|rfl <;> decide)
  exact ⟨_,(Steps.block _ safe).seq path,(same.mono own).trans endFrame,out⟩

private def packOps : Ops :=
  [.add 30 14 10,.add 31 0 12,.sub 32 11 8,.sub 32 32 9,.add 27 32 9,.const 28 0]
def publishGamma : Text := .seq (block packOps) (.seq copyWords (block publishOps))

theorem publishGamma_run (x : Call) {m : Memory} (p : PacketData x.w x.request.payload m)
    (header : HeaderData x m) (words : ∀ z ∈ gammaWords x.g, bits z ≤ (x.w.env 0).width) :
    ∃ u, Steps x.w publishGamma m u (8*(gammaWords x.g).length+14) ∧
      SameOutside (footprint x.w) m u ∧ PacketData x.w (0::gammaWords x.g) u := by
  let b := x.w.ptr
  let G := (gammaWords x.g).length
  have hi := p.room
  have above : 257 < b := x.w.above
  have plen : x.request.payload.length=x.matrixLen+2+G := by change _ = _+2+(gammaWords x.g).length; rw [x.total_length,x.gamma_length]
  have start : x.gammaPtr=b+1+x.matrixLen+2 := rfl
  have lp : b+2<x.gammaPtr := by omega
  have lo : 257 < x.gammaPtr := by omega
  have srcHi : x.gammaPtr+G≤x.w.hi := by omega
  have dstHi : b+2+G≤x.w.hi := by omega
  have m0 : m 0 = b := p.base
  have h8 := header.probeLen
  have h11 := header.len
  have h14 := header.gamma
  have h9 := header.one
  have h10 := header.zero
  have h12 := header.two
  have cut : (x.request.payload.length : ℤ)-((x.matrixLen+1 : ℕ) : ℤ) = ((G+1 : ℕ) : ℤ) := by omega
  have cut' : ((G+1 : ℕ) : ℤ)-1 = (G : ℤ) := by omega
  have add₂ : (b : ℤ)+2 = ((b+2 : ℕ) : ℤ) := by omega
  have add₁ : (G : ℤ)+1 = ((G+1 : ℕ) : ℤ) := by omega
  have w (i : ℕ) (hi : i≤x.w.hi) : addressBits i ≤ (x.w.env 0).width := addrWord x.w hi
  have wG := w G (by omega)
  have wGi := w (G+1) (by omega)
  have wP := w x.gammaPtr (by omega)
  have wK := w (x.matrixLen+1) (by omega)
  have wL := w x.request.payload.length (by omega)
  have w1 : bits 1 ≤ (x.w.env 0).width := w 1 (by omega)
  have w2 : bits 2 ≤ (x.w.env 0).width := w 2 (by omega)
  have w0 : bits 0 ≤ (x.w.env 0).width := Nat.zero_le _
  let t := evalBlock packOps m
  have safe : safeBlock x.w packOps m := by
    simp [-Nat.cast_add,-Int.natCast_add,packOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,m0,h8,h11,h14,h9,h10,h12,cut,cut',
      (w b (by omega)),wG,wGi,wP,wK,wL,w1,w2,w0] <;> omega
  have touches : writesIn scanRegs packOps m := by
    simp [scanRegs,packOps,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have frm : SameOutside scanRegs m t := evalBlock_frame touches
  have fixed : SameOutside {27,28,30,31,32} m t := evalBlock_frame (by
    simp [packOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have view : Cursor t x.gammaPtr (b+2) G ∧ t 27 = (G+1 : ℕ) ∧ t 28 = 0 := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    all_goals
      simp [-Nat.cast_add,-Int.natCast_add,t,packOps,evalBlock,Named.Op.lower,bank,Op.eval,
        Finsupp.update_apply,m0,h8,h11,h14,h9,h10,h12,cut,cut',add₂,add₁]
  have old := (x.payload_reads (read_packet p)).2.2
  have src := old.congr (fun i hi => scan_keeps frm (Or.inr (by omega)))
  obtain ⟨v,cp,vf,vread⟩ := copy_run (gammaWords x.g) words view.1 src lo (by omega) srcHi dstHi (Or.inl lp)
  have kept (i : ℕ) (h : i<30 ∨ i=257) : v i = t i := vf i (by
    simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]; omega)
  have base := (kept 0 (by omega)).trans ((fixed 0 (by decide)).trans m0)
  have br := (kept 1 (by omega)).trans ((fixed 1 (by decide)).trans p.brkReg)
  have high := (kept 2 (by omega)).trans ((fixed 2 (by decide)).trans p.top)
  have one := (kept 9 (by omega)).trans view.1.one
  obtain ⟨pub,pubFrame,result⟩ := publish_run (gammaWords x.g) base br high one
    ((kept 27 (by omega)).trans view.2.1) ((kept 28 (by omega)).trans view.2.2) dstHi w0 vread
  have wc : copyCells (b+2) G ⊆ footprint x.w := by
    intro i hi
    rcases Finset.mem_union.mp hi with rr | dd
    · exact scan_owned _ ((by decide : copyRegs ⊆ scanRegs) rr)
    · obtain ⟨low,upper⟩ := Finset.mem_Ico.mp dd
      exact cell_owned _ (by omega) (by omega)
  have path := (Steps.block _ safe).seq (cp.seq pub)
  have eq : 6+(8*(gammaWords x.g).length+3+5)=8*(gammaWords x.g).length+14 := by omega
  exact ⟨_,eq ▸ path,(frm.mono (scan_owned _)).trans ((vf.mono wc).trans pubFrame),result⟩

end LinftySVP.Layered.Main.Impl.Preprocess
