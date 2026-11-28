import LinftySVP.Layered.Impl.Build.Controller
import LinftySVP.Layered.Impl.Build.Control
import LinftySVP.Layered.Impl.Build.StartFrame

/-! A stop at any depth and a root success both publish the exact same returned child packet.
The tag and the active-page pointer are read before any potentially clobbered child register. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open Merge.Words

private abbrev inspectWrites := Finset.Ico 140 147

private theorem inspect_address {w : Window} {m : Memory} (n f c : ℕ) (base : m 0 = w.ptr)
    (head : m w.ptr = n) (active : m (w.ptr+n+1) = f) (cp : m (w.ptr+n+1+2) = c)
    (lo : w.ptr+n+1 ≤ f) (gap : f+2 < c) (cap : c+1 < w.hi) :
    let u := evalBlock Controller.inspectAddress m
    Steps w (block Controller.inspectAddress) m u 10 ∧ SameOutside inspectWrites m u ∧
      u 142 = (f-(w.ptr+n+1) : ℕ) ∧ u 143 = (c+1 : ℕ) := by
  have above := w.above
  let b := w.ptr+n+1
  let tr : List Instruction := [.lit 146 1,.load 140 0 w.ptr n,.add 140 0 140 w.ptr n,.add 140 140 146 (w.ptr+n) 1,
    .load 141 140 b f,.sub 142 141 140 f b,.lit 143 2,.add 143 140 143 b 2,.load 143 143 (b+2) c,.add 143 143 146 c 1]
  have ok : Merge.Words.valid w inspectWrites tr m := by
    simp (disch := omega) [tr,b,inspectWrites,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.value,
      Instruction.dest,Finsupp.update_apply,base,head,active,cp] <;> omega
  obtain ⟨safe,fr,ev⟩ := Merge.Words.trace (by change 256 < _; omega) ok
  change evalBlock Controller.inspectAddress m = _ at ev
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [ev]; simp [tr,b,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

private theorem inspect_tag {w : Window} {m : Memory} (p : ℕ) (v : ℤ) (arg : m 143 = p) (tag : m p = v)
    (cap : p < w.hi) (hi : ctl < w.hi) (wd : bits v ≤ (w.env 0).width) :
    let ops : Ops := [.load 144 143,.const 145 0,.sub 144 145 144]
    let z := evalBlock ops m
    Steps w (block ops) m z 3 ∧ SameOutside ({144,145} : Finset ℕ) m z ∧ z 144 = -v := by
  let tr : List Merge.Signed.Line := [.load 144 143 p v,.lit 145 0,.sub 144 145 144 0 v]
  have ok : Merge.Signed.valid w {144,145} tr m := by
    simp [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.put,Merge.Signed.Line.value,
      Merge.Signed.Line.dest,Merge.Signed.Line.sub,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,arg,tag,cap,wd,
      show bits (0 : ℤ) = 0 from rfl]
  obtain ⟨safe,fr,ev⟩ := Merge.Signed.trace hi ok
  change evalBlock [.load 144 143,.const 145 0,.sub 144 145 144] m = _ at ev
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [ev]; simp [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.value,Merge.Signed.Line.dest,
    Layered.Refines.Arithmetic.eval,Finsupp.update_apply]

private theorem inspect {x : Ctx} {σ : Node x.a.n} {m : Memory} (tag : ℤ) (tail : List ℤ)
    (fr : Frame x σ m) (ret : Back x (tag::tail) m) (wd : bits tag ≤ (x.w.env 0).width) :
    ∃ z, Steps x.w Controller.inspectResult m z 13 ∧ SameOutside inspectWrites m z ∧
      z 142 = (x.slot σ.ctx.length-x.base : ℕ) ∧ z 144 = -tag := by
  have dep := fr.valid.depth
  have low := x.slot_low σ.ctx.length
  have before := x.scalar_room (i := σ.ctx.length) (by omega)
  have room := ret.room; rw [x.child_top] at room
  simp only [List.length_cons] at room
  obtain ⟨first,fa,offset,next⟩ := inspect_address x.payload.length (x.slot σ.ctx.length) x.child.ptr
    ret.base fr.call.head fr.call.active fr.call.child (Nat.le_add_right ..) (by omega) (by omega)
  let u := evalBlock Controller.inspectAddress m
  have old := fa (x.child.ptr+1) (by simp [inspectWrites]; have := x.child.above; omega)
  have read : m (x.child.ptr+1) = tag := ret.word 0 (by simp)
  obtain ⟨last,fb,out⟩ := inspect_tag (x.child.ptr+1) tag next (old.trans read) (by omega)
    (ctl_lt x) wd
  exact ⟨_,first.seq last,fa.trans (fb.mono (by decide)),(fb 142 (by decide)).trans offset,out⟩

private theorem back_keep {x : Ctx} {m u : Memory} {out : List ℤ} (h : Back x out m)
    (same : SameOutside inspectWrites m u) : Back x out u := by
  have above := x.child.above
  have get (i) (hi : 147 ≤ i) := same i (by simp [inspectWrites]; omega)
  exact ⟨(same 0 (by decide)).trans h.base,(same 1 (by decide)).trans h.brkReg,(same 2 (by decide)).trans h.top,
    (get 257 (by decide)).trans h.brk,h.room,(get _ (by omega)).trans h.head,
    fun i hi => (get _ (by omega)).trans (h.word i hi)⟩

private theorem final_transfer {x : Ctx} {m : Memory} {out : List ℤ} (h : PacketData x.w out m) :
    PacketData x.w out (m.update ctl 1) := by
  have above := x.w.above
  have keep (i : ℕ) (ne : i ≠ 256) : (m.update ctl 1) i = m i :=
    SameOutside.update_singleton _ _ _ i (by simpa only [show ctl=256 from rfl,Finset.mem_singleton] using ne)
  exact ⟨(keep 0 (by decide)).trans h.base,(keep 1 (by decide)).trans h.brkReg,(keep 2 (by decide)).trans h.top,
    (keep 257 (by decide)).trans h.brk,h.room,(keep _ (by omega)).trans h.head,fun i hi => (keep _ (by omega)).trans (h.word i hi)⟩

private theorem inspected_publish {x : Ctx} {σ : Node x.a.n} {m : Memory} (tag : ℤ) (tail : List ℤ)
    (frame : Frame x σ m) (ret : Back x (tag::tail) m) (width : WordBound x.a (tag::tail)) :
    ∃ u z, Steps x.w Controller.inspectResult m u 13 ∧ SameOutside (footprint x.w) m u ∧
      u 142 = (x.slot σ.ctx.length-x.base : ℕ) ∧ u 144 = -tag ∧
      Steps x.w publishPacket u z (8*(tag::tail).length+22) ∧ SameOutside (footprint x.w) u z ∧
      PacketData x.w (tag::tail) z ∧ z 4 = 0 := by
  have tagW := (width tag List.mem_cons_self).trans ((payload_fits_word x.a).trans
    (x.fits.2.trans (show x.w.width ≤ (x.w.env 0).width by simp [Window.env]; omega)))
  obtain ⟨u,path,fr,diff,flag⟩ := inspect tag tail frame ret tagW
  have above := x.w.above
  have low := x.base_low
  obtain ⟨z,run,fs,packet,off⟩ := publish_path (back_keep ret fr)
    ((fr _ (by simp [inspectWrites]; omega)).trans frame.call.head)
    ((fr _ (by simp [inspectWrites]; omega)).trans frame.call.child) width
  refine ⟨u,z,path,fr.mono ?_,diff,flag,run,fs,packet,off⟩
  intro i hi
  apply Finset.mem_union_left
  simp [inspectWrites] at hi; simp; omega

private theorem start_fee_for_exit (x : Ctx) : 64 ≤ unit x := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  change 64*64 ≤ 10^60*(x.a.n+x.a.S+1)^128
  exact (by decide : 64*64 ≤ 10^60).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem stop_receive {x : Ctx} {σ : Node x.a.n} {m : Memory} (why : Stop)
    (frame : Frame x σ m) (ret : Back x [-((why.ctorIdx+1 : ℕ) : ℤ)] m) (normal : Text) :
    ∃ u k, Steps x.w (.seq Controller.inspectResult (.ifPos 144 publishPacket normal)) m u k ∧
      k ≤ 4*unit x+16 ∧ SameOutside (footprint x.w) m u ∧ PacketData x.w [-((why.ctorIdx+1 : ℕ) : ℤ)] u ∧
      u 4 = 0 := by
  let tag := -((why.ctorIdx+1 : ℕ) : ℤ)
  have small : bits tag ≤ 3 := by cases why <;> decide
  have cap : 3 ≤ payloadBits x.a := by unfold payloadBits primeBits; omega
  have width : WordBound x.a [tag] := fun z hz => (List.mem_singleton.mp hz) ▸ small.trans cap
  obtain ⟨u,z,start,fs,_,flag,run,fr,data,off⟩ := inspected_publish tag [] frame ret width
  have width' : bits (u 144) ≤ (x.w.env 0).width := by
    rw [flag]; change bits (-tag) ≤ _
    have ne : bits (-tag) = bits tag := by simp [bits,FasterSVP.RAM.bits]
    exact ne ▸ small.trans (cap.trans ((payload_fits_word x.a).trans (x.fits.2.trans (by simp [Window.env]; omega))))
  have yes := Steps.ifTrue (r := (144 : Fin 256)) (b := normal) (by change 0 < u 144; rw [flag]; dsimp [tag]; omega)
    (ctl_lt x) width' run
  have enough := start_fee_for_exit x
  exact ⟨z,_,start.seq yes,by change 13+(1+(8*1+22)) ≤ _; omega,fs.trans fr,data,off⟩

theorem root_receive {x : Ctx} {σ : Node x.a.n} {m : Memory} (xs : List (Vec x.a.n))
    (empty : σ.ctx = []) (frame : Frame x σ m) (ret : Back x (answerWords listWords (.ok xs)) m)
    (width : WordBound x.a (answerWords listWords (.ok xs))) :
    ∃ u k, Steps x.w leafReceive m u k ∧ k ≤ 4*unit x+16*(answerWords listWords (.ok xs)).length ∧
      SameOutside (footprint x.w) m u ∧ PacketData x.w (answerWords listWords (.ok xs)) u ∧ u 4 = 0 := by
  obtain ⟨u,z,start,fs,diff,flag,run,fr,data,off⟩ := inspected_publish 0 (listWords xs) frame ret width
  have zero : u 142 = 0 := by simpa [empty,Ctx.slot_zero] using diff
  let z' := z.update ctl 1
  have inner := Steps.ifFalse (r := (142 : Fin 256)) (a := Controller.finishNested)
    (by change ¬ 0 < u 142; omega) (ctl_lt x) (word01 x.w (Or.inl zero)) run
  have outer := Steps.ifFalse (r := (144 : Fin 256)) (a := publishPacket)
    (by change ¬ 0 < u 144; omega) (ctl_lt x) (word01 x.w (Or.inl (by simpa using flag))) inner
  have own : ctl ∈ footprint x.w := Finset.mem_union_left _ (Finset.mem_range.mpr (by decide))
  have enough := start_fee_for_exit x
  refine ⟨_,_,start.seq outer,?_,fs.trans ((fr.update own 1).update own 1),
    final_transfer (final_transfer data),?_⟩
  · change 13+(1+(1+(8*(0::listWords xs).length+22)+2)+2) ≤ 4*unit x+16*(0::listWords xs).length
    omega
  · simpa [Finsupp.update_apply,show ctl=256 from rfl] using off

end LinftySVP.Layered.Main.Impl.Build
