import LinftySVP.Layered.Impl.Terminal.OccurrenceBank
import LinftySVP.Layered.Impl.Terminal.SlotPrices

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Merge

private theorem scale_path {x : ScanPacket} {j : Fin x.a.n} {m : Memory} (p : Prepared x j m) (fit : x.Fits)
    (eb : Label.ratFits x.grid.ell (x.w.env 0).width) :
    let v := evalBlock scaleOps m
    Steps x.w (block scaleOps) m v 6 ∧ SameOutside ({110,125,126,245}:Finset ℕ) m v ∧
      v 125=x.grid.ell.num ∧ v 126=(x.grid.ell.den : ℤ) := by
  let addr := Layout.ell x.w x.a.n
  have b := bounds x fit; have lo : 257 < addr := b.ell; have hi : addr+1 < x.w.hi := b.ellEnd
  have low := fit.low; have before := b.start; have stop := b.cofactorEnd; have masks := b.masks; have recs := b.records
  have read := (packet_rows x p.tape.packet).scale
  have word := p.slots (34,(addr : ℤ)) (by simp [bindings,addr])
  obtain ⟨head,f,ptr⟩ := DirectoryBank.load (w := x.w) 110 p.spill word low (by omega) (Rank.address_word x.w (by change addr ≤ x.w.hi; omega))
  let t := evalBlock (Machine.loadSlot 110 34) m
  have n : t addr=x.grid.ell.num := (f _ (by simp; omega)).trans read.num
  have d : t (addr+1)=(x.grid.ell.den : ℤ) := (f _ (by simp; omega)).trans read.den
  have a : t 110=(addr : ℤ) := ptr
  have one : t 241=1 := (f 241 (by decide)).trans p.one
  let ops : Ops := [.load 125 110,.add 110 110 Machine.one,.load 126 110]
  let tr : List Signed.Line := [.load 125 110 addr x.grid.ell.num,.add 110 110 241 addr 1,.load 126 110 (addr+1) x.grid.ell.den]
  have aw : addressBits addr ≤ (x.w.env 0).width := Rank.address_word x.w (i := addr) (by change addr ≤ x.w.hi; omega)
  have w1 : bits (1 : ℤ) ≤ (x.w.env 0).width := Rank.address_word x.w (by omega : 1 ≤ x.w.hi)
  have nn := eb.1; have dd : addressBits x.grid.ell.den ≤ (x.w.env 0).width := eb.2
  have good : Signed.valid x.w {110,125,126} tr t := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,a,one,n,d,aw,w1,nn,dd] <;> omega
  obtain ⟨safe,g,replay⟩ := Signed.trace (by omega) good
  change safeBlock x.w ops t at safe; change writesIn {110,125,126} ops t at g; change evalBlock ops t=_ at replay
  rw [show scaleOps=Machine.loadSlot 110 34++ops from rfl,Signed.eval_append]
  refine ⟨Sequence.blocks _ _ head (Steps.block _ safe),(f.union_trans (evalBlock_frame g)).mono (by decide),?_,?_⟩
  all_goals change evalBlock ops t _=_; rw [replay]; simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Finsupp.update_apply]

theorem record_header (x : ScanPacket) {j : Fin x.a.n} {m : Memory} (p : Prepared x j m) (fit : x.Fits) (wide : stdWidth x.a ≤ x.w.width)
    (width : Widths x) (small : x.grid.gamma.u j < x.grid.gamma.p) :
    let u := evalBlock labelHead m
    Steps x.w (block labelHead) m u 40 ∧ SameOutside headRegs m u ∧ Tape x j u ∧ Bank x j u ∧ Cursor x 0 u ∧ u 140=x.total := by
  have room := bounds x fit; have low := fit.low; have before := room.start; have masks := room.masks; have recs := room.records; have cap := room.cofactorEnd
  have ew : payloadBits x.a ≤ (x.w.env 0).width := (payload_fits_word _).trans (wide.trans (by simp [Window.env]; omega))
  obtain ⟨scale,f,ellNum,ellDen⟩ := scale_path p fit ⟨width.scale.1.trans ew,width.scale.2.trans ew⟩
  let t := evalBlock scaleOps m
  have high (i : ℕ) (hi : 257 < i) := f i (by simp; omega)
  have matchSlot (a : Load) (mem : a ∈ headerReads) : ∃ v : ℤ, (a.2,v) ∈ bindings x j := by
    simp only [headerReads,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bindings]
  have valid : ∀ a ∈ headerReads, a.1.val≠244 ∧ a.1.val≠245 := by
    intro a he; simp only [headerReads,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have spill := (f 244 (by decide)).trans p.spill
  have load := loads_path (w := x.w) headerReads t spill low (fun a mem => by
    obtain ⟨v,hv⟩ := matchSlot a mem
    have idx := List.mem_map_of_mem (f := Prod.fst) hv
    simp [bindings] at idx
    exact ⟨(valid _ mem).1,by omega,((high _ (by omega)).trans (p.slots _ hv)) ▸ binding_word fit wide width small hv⟩)
  obtain ⟨g,read⟩ := loaded headerReads t spill low valid (by decide)
  let y := evalBlock (loads headerReads) t
  let ops : Ops := [.const 130 0]
  let u := evalBlock ops y
  have safe : safeBlock x.w ops y := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits 0=0 by rfl]; omega
  have h := block_frame (D := {130}) ops y (by decide)
  have fr : SameOutside headRegs m u := ((f.union_trans g).union_trans h).mono (by decide)
  have get (r : Fin 256) (slot : ℕ) (z : ℤ) (nr : r.val≠130) (src : (r,slot) ∈ headerReads) (v : (slot,z) ∈ bindings x j) :
      u r.val=z := (h _ (by simp [nr])).trans ((read _ src).trans ((high (x.s+slot) (by omega)).trans (p.slots _ v)))
  have reg (r : ℕ) (nr : r ∉ headRegs) := fr r nr
  have outside (i : ℕ) (hi : 257 < i) := reg i (fun mem => by have := Finset.mem_range.mp ((by decide : headRegs ⊆ Finset.range 257) mem); omega)
  have later := g.union_trans h
  rw [labelHead,Signed.eval_append,Signed.eval_append]
  refine ⟨Sequence.blocks _ _ (Sequence.blocks _ _ scale load) (Steps.block _ safe),fr,p.tape.keep (fun i lo _ => outside i (by have := x.w.above; omega))
    (fun i _ => outside _ (by omega)),⟨⟨(later 125 (by decide)).trans ellNum,(later 126 (by decide)).trans ellDen,
      (reg 240 (by decide)).trans p.zero,(reg 241 (by decide)).trans p.one,(reg 242 (by decide)).trans p.two⟩,(reg 244 (by decide)).trans p.spill,
      ?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · apply get 129 2 _ (by decide) (by decide); simp [bindings]
  · exact get 132 10 _ (by decide) (by decide) (by simp [bindings])
  · exact get 133 13 _ (by decide) (by decide) (by simp [bindings])
  · exact get 134 33 _ (by decide) (by decide) (by simp [bindings])
  · exact get 135 42 _ (by decide) (by decide) (by simp [bindings])
  · exact get 136 43 _ (by decide) (by decide) (by simp [bindings])
  · exact get 137 41 _ (by decide) (by decide) (by simp [bindings])
  · simp [u,ops,evalBlock,Named.Op.lower,bank,Op.eval]
  · simpa [parked] using get 131 12 _ (by decide) (by decide) (show (12,(x.leftBase : ℤ)) ∈ bindings x j by simp [bindings])
  · simpa using get 138 14 _ (by decide) (by decide) (show (14,(x.areas.records : ℤ)) ∈ bindings x j by simp [bindings])
  · simpa using get 139 15 _ (by decide) (by decide) (show (15,(x.areas.masks : ℤ)) ∈ bindings x j by simp [bindings])
  · exact get 140 30 (x.total : ℤ) (by decide) (by decide) (by simp [bindings])

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
