import LinftySVP.Layered.Enumeration.Impl.Collect.Quotient

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open private
  Candidate.IntegerPreimage.entryEnd Candidate.IntegerPreimage.areaEnd
  Candidate.IntegerPreimage.productAddr Candidate.IntegerPreimage.workspace_capacity
  Candidate.IntegerPreimage.KernelRegs.dim Candidate.IntegerPreimage.KernelRegs.one
  Candidate.IntegerPreimage.KernelRegs.zero Candidate.IntegerPreimage.KernelRegs.product
  Candidate.IntegerPreimage.numerator Candidate.IntegerPreimage.scaleFactor
  Candidate.IntegerPreimage.integralMatrix Candidate.IntegerPreimage.integralRhs
  from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

private def tagPrefix (accept : Bool) : Ops :=
  if accept then [.add 21 7 4, .add 23 0 4, .store 23 5]
  else [.const 21 1, .add 23 0 4, .const 24 (-1), .store 23 24]

private theorem return_tagged {W w : Window} {m : Memory} {zs : List ℤ}
    (accept : Bool) (high : w.hi ≤ W.hi) (room : w.ptr+zs.length+2 ≤ w.hi)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi) (one : m 4 = 1)
    (accepted : accept = true → m 7 = zs.length ∧ m 5 = 0)
    (rejected : accept = false → zs = []) (data : Stored m (w.ptr+2) zs) :
    Path W (footprint w) (block (tagPrefix accept ++ publishPacket)) m 8
      (PacketData w ((if accept then 0 else -1) :: zs)) := by
  let ops := tagPrefix accept; let t := evalBlock ops m
  let xs : List ℤ := (if accept then 0 else -1)::zs
  have hxs : xs.length = zs.length+1 := rfl; have above := w.above
  have owned : w.ptr+1 ∈ footprint w := packetCell (by omega) (by omega)
  have safe : safeBlock W ops m := by
    cases h : accept
    · have neg : bits (-1 : ℤ) ≤ (W.env 0).width := show bits (1 : ℤ) ≤ _ from addressWord W (n := 1) (by omega)
      collect_eval [ops,tagPrefix,h,base,one,(by omega),neg]
    · obtain ⟨size,zero⟩ := accepted h
      collect_eval [ops,tagPrefix,h,base,one,(by omega),size,zero]
  have writes : writesIn (footprint w) ops m := by
    cases h : accept <;> collect_eval [ops,tagPrefix,h,base,one,(by omega),owned,footprint]
  have stable (i : ℕ) (ne : i ≠ 21 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ w.ptr+1) : t i = m i := by
    obtain ⟨h1,h2,h3,h4⟩ := ne
    cases h : accept <;> collect_eval [t,ops,tagPrefix,h,base,one,(by omega),h1,h2,h3,h4]
  have tag : t (w.ptr+1) = if accept then 0 else -1 := by
    cases h : accept
    · collect_eval [t,ops,tagPrefix,h,base,one,(by omega)]
    · collect_eval [t,ops,tagPrefix,h,base,one,(by omega),(accepted h).2]
  have len : t 21 = xs.length := by
    rw [hxs]; cases h : accept
    · rw [rejected h]; collect_eval [t,ops,tagPrefix,h,base,one,(by omega),(by omega)]
    · have n : 21 ≠ w.ptr+1 := by omega
      collect_eval [t,ops,tagPrefix,h,base,one,(by omega),n,(accepted h).1]
  have rest : Stored t (w.ptr+1) xs := fun i hi => by
    cases i with
    | zero => simpa [xs] using tag
    | succ j =>
      rw [stable _ (by omega),show w.ptr+1+(j+1) = w.ptr+2+j by omega]
      exact data j (by rw [hxs] at hi; omega)
  obtain ⟨pub,kept,closed⟩ := publish_path high (by omega : w.ptr+xs.length+1 ≤ w.hi)
    ((stable 0 (by omega)).trans base) ((stable 1 (by omega)).trans brk)
    ((stable 2 (by omega)).trans top) ((stable 4 (by omega)).trans one) len rest
  refine ⟨_,ops.length+publishPacket.length,block_append_step safe pub,?_,(evalBlock_frame writes).trans kept,closed⟩
  cases h : accept <;> simp [ops,tagPrefix,h,publishPacket]

theorem reject_path {W w : Window} {xs : List ℤ} {m : Memory}
    (high : w.hi ≤ W.hi) (pkt : PacketData w xs m) (one : m 4 = 1)
    (room : w.ptr+2 ≤ w.hi) :
    Path W (footprint w) (block rejectOps) m 8 (PacketData w [-1]) :=
  return_tagged false high room pkt.base pkt.brkReg pkt.top one (by intro h; cases h) (fun _ => rfl)
    (fun i hi => by simp at hi)

theorem recover_path {p : Prices} {a : Input} {w : Window} {x : Vec a.n} {m : Memory}
    (high : w.hi ≤ (p.window a).hi) (fit : sized w a 2 (coordinatePayload a x))
    (pkt : PacketData w (coordinatePayload a x) m) (data : CoordinatePreimage a w x m)
    (two : m 6 = 2) (hx : x ∈ lattice a.B) (bound : ∀ i, bits (coord a.B x i) ≤ p.coordinate.atInput a) :
    Path (p.window a) (footprint w) quotientReply m (9*a.n+14)
      (PacketData w (0 :: List.ofFn (coord a.B x))) := by
  let C := Candidate.IntegerPreimage.integralMatrix a x
  let y := Candidate.IntegerPreimage.integralRhs a x
  let d := Candidate.IntegerPreimage.scaleFactor C a.valid.1
  let b := Candidate.IntegerPreimage.entryEnd w (coordinatePayload a x)
  let src := Candidate.IntegerPreimage.productAddr b a.n
  let xs := List.ofFn (Candidate.IntegerPreimage.numerator C y)
  let zs := List.ofFn (coord a.B x)
  have xn : xs.length = a.n := List.length_ofFn; have zn : zs.length = a.n := List.length_ofFn
  have cap := Candidate.IntegerPreimage.workspace_capacity a fit
  have rp : src + xs.length ≤ w.hi := by
    change Candidate.IntegerPreimage.areaEnd a.n b ≤ w.hi at cap
    simp only [src,Candidate.IntegerPreimage.areaEnd,Candidate.IntegerPreimage.productAddr,xn] at cap ⊢
    have := Nat.le_mul_of_pos_right a.n a.valid.1; omega
  have sep : w.ptr+2+xs.length ≤ src := by
    unfold src Candidate.IntegerPreimage.productAddr
    rw [xn, show b = w.ptr+(coordinatePayload a x).length+1 from rfl, coordinatePayload_length]; omega
  have widths := kernel_width p a
  have coord : xs.map (· / d) = zs := List.ext_getElem (by simp [xs,zs]) fun i _ h₂ => by
    simp only [xs,zs,List.getElem_map,List.getElem_ofFn]; exact exact_ediv_coord a x hx ⟨i, by simpa [zs] using h₂⟩
  have r := data.1.regs; have one := Candidate.IntegerPreimage.KernelRegs.one r
  have zero := Candidate.IntegerPreimage.KernelRegs.zero r; have dim := Candidate.IntegerPreimage.KernelRegs.dim r
  obtain ⟨v,u,k,start,loop,paid,frame,out,regs⟩ := quotientLoop xs d high pkt.base one zero two
    (xn.symm ▸ dim) (Candidate.IntegerPreimage.KernelRegs.product r) data.1.factor sep rp
    data.1.numeratorWords (fun z hz => bits_of_natAbs (data.1.numeratorSize z hz) (by omega))
    (bits_of_natAbs data.1.factorSize (by omega))
    (fun z hz => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; rw [exact_ediv_coord a x hx i]; exact (bound i).trans (coordinateWidth p a))
  obtain ⟨t,j,close,hj,ft,post⟩ := return_tagged true high (by omega : w.ptr+zs.length+2 ≤ w.hi)
    ((regs 0 (by decide)).trans pkt.base) ((regs 1 (by decide)).trans pkt.brkReg)
    ((regs 2 (by decide)).trans pkt.top) ((regs 4 (by decide)).trans one)
    (fun _ => ⟨(regs 7 (by decide)).trans (zn.symm ▸ dim),(regs 5 (by decide)).trans zero⟩)
    (by intro h; cases h) (coord ▸ out)
  exact ⟨t,3+(k+j),start.seq (loop.seq close),by omega,frame.trans ft,post⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
