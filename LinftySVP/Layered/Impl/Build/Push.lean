import LinftySVP.Layered.Impl.Build.PushEntry
import LinftySVP.Layered.Impl.Build.Delivery

/-! All caller code around the numerical right-vector kernel, including the
two distinct buffers for the sampled and derived offsets. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open private inspect inspectWrites from LinftySVP.Layered.Impl.Build.ReceiveExit
open private Controller.push from LinftySVP.Layered.Impl.Build.Controller
open private changed_subset from LinftySVP.Layered.Impl.Build.PushKernel
open private unit_size from LinftySVP.Layered.Impl.Build.Frame

private theorem kernel_owned (x : Ctx) {i : ℕ} (live : i ≤ x.k.val) : kernelWrites x i ⊆ footprint x.w := by
  obtain ⟨b,cu,l,r,ma,wi,ta,ls,room⟩ := page_order x i
  have bound := x.vector_room live
  have above := x.w.above
  have low := x.base_low
  have high := x.child_room
  have c := (x.slot_mono (show i ≤ x.k.val+1 by omega)).trans x.child_ptr.ge
  intro p hp
  simp only [kernelWrites,tempBank,footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at hp ⊢
  omega

def VectorRun (x : Ctx) (σ : Node x.a.n) (v : Vec x.a.n) (B : ℕ) : Prop := ∀ m : Memory,
  Reloaded x σ.ctx.length σ.level m → m 0 = x.w.ptr → Stored m (x.w.ptr+1) x.payload →
  Stored m (x.current σ.ctx.length) (wordsV σ.c) → Stored m (x.leftOffset σ.ctx.length) (wordsV v) →
  ∃ u k, Steps x.w Controller.rightVector m u k ∧ k ≤ B ∧ SameOutside (rightWrites x σ.ctx.length) m u ∧
    Stored u (x.rightOffset σ.ctx.length) (wordsV (reduceCoset x.basis (v-σ.c)))

private theorem sample_base {m u : Memory} {p n : ℕ}
    (fr : SameOutside (insert 172 (Leaf.Copy.writes p n)) m u) (lo : 257 ≤ p) : u 0 = m 0 :=
  fr 0 (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)

private theorem split_run {x : Ctx} {B : ℕ} {σ : Node x.a.n} {m : Memory} (v : Vec x.a.n)
    (kernel : VectorRun x σ v B) (width : WordBound x.a (wordsV v)) (top : σ.top = .fresh)
    (frame : ActiveFrame x σ m) (regs : Reloaded x σ.ctx.length σ.level m)
    (sup : Except.ok v ∈ (shift x.a.S x.d).value.support) (back : Back x (0::wordsV v) m) :
    ∃ u j, Steps x.w Controller.push m u j ∧ j ≤ B+8*(wordsV v).length+
      8*(x.common.length+4*x.a.n)+63 ∧ SameOutside (footprint x.w) m u ∧
      Landed x (ActiveFrame x) (afterOffset x σ (.ok v)) u := by
  let i := σ.ctx.length
  have dep := frame.valid.depth
  have pos := frame.valid.top; rw [top] at pos
  have next : i+1 ≤ x.k.val := by change 0 < σ.level at pos; dsimp [i]; omega
  have live : i ≤ x.k.val := by omega
  obtain ⟨base,cu,l,r,ma,wi,ta,ls,room⟩ := page_order x i
  obtain ⟨a,b,ptr,copy,fc,regs',sample⟩ := save_sample v regs live back width
  have above := x.w.above
  have low := x.base_low
  have keep (j : ℕ) (lo : x.w.ptr ≤ j) (hi : j < x.leftOffset i) : b j = m j :=
    sample_keeps fc (by omega) (Or.inl hi)
  have original := frame.call.payload.keep (u := b) (fun j lo hi =>
    keep j (by omega) (by unfold Ctx.base at base; omega))
  have parent := frame.input.data.keep (u := b) (fun j lo hi => by
    change x.current i ≤ j at lo
    change j < x.current i+(wordsV σ.c).length at hi
    rw [vector_length] at hi
    exact keep _ (by omega) (by omega))
  have baseReg : b 0 = x.w.ptr := (sample_base (p := x.leftOffset i) fc (by omega)).trans frame.call.base
  obtain ⟨z,k,vec,paid,fz,right⟩ := kernel b regs' baseReg original parent sample
  have bound := x.vector_room live
  have nn := vector_length v
  have actual : Stored z (x.leftOffset i) (wordsV v) := sample.keep (fun j lo hi => by
    change x.leftOffset i ≤ j at lo
    change j < x.leftOffset i+(wordsV v).length at hi
    exact right_heap (i := i) fz (by omega) (by omega) (Or.inl (by omega)))
  have same : SameOutside (kernelWrites x i) m z :=
    (fc.mono (changed_subset x i).1).trans (fz.mono (changed_subset x i).2)
  have saved := split_page v frame top same actual right
  obtain ⟨e,u,j,down,enter,hj,fu,land⟩ := enter_left frame.valid top sup regs' fz saved width
  exact ⟨u,_,ptr.seq (copy.seq (vec.seq (down.seq (enter.seq (Steps.skip _ _))))),by omega,
    (same.mono (kernel_owned x live)).trans (fu.mono (area_owned x (i+1) next)),land⟩

theorem push_bounded {x : Ctx} {B : ℕ} {σ : Node x.a.n} {m : Memory} (v : Vec x.a.n)
    (kernel : VectorRun x σ v B) (width : WordBound x.a (wordsV v)) (top : σ.top = .fresh) (frame : ActiveFrame x σ m)
    (sup : Except.ok v ∈ (shift x.a.S x.d).value.support) (back : Back x (answerWords wordsV (.ok v)) m) :
    ∃ u j, Steps x.w offsetReceive m u j ∧ j ≤ B+2*unit x+16*(answerWords wordsV (.ok v)).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x (ActiveFrame x) (afterOffset x σ (.ok v)) u := by
  obtain ⟨a,tag,fa,_,on⟩ := inspect 0 (wordsV v) frame.toFrame back (Nat.zero_le _)
  have zero : a 144 = 0 := by simpa only [neg_zero] using on
  have bk := fa.mono (show inspectWrites ⊆ tempBank by decide)
  have f := frame.bank bk
  obtain ⟨load,fl,regs⟩ := reload_path f.toFrame
  obtain ⟨z,j,run,paid,fz,land⟩ := split_run v kernel width top (f.bank fl) regs sup ((back.bank bk).bank fl)
  have select := Steps.ifFalse (r := (144:Fin 256)) (a := publishPacket) (by change ¬0 < a 144; omega)
    (ctl_lt x) (word01 x.w (Or.inl zero)) (load.seq run)
  have bankSub : tempBank ⊆ footprint x.w := by
    intro p hp; apply Finset.mem_union_left; simp [tempBank] at hp; simp; omega
  have fee := unit_size x
  have cost : 8*(x.common.length+4*x.a.n)+120 ≤ 2*unit x := by rw [x.common_length]; nlinarith
  refine ⟨_,_,tag.seq select,?_,(bk.mono bankSub).trans ((fl.mono bankSub).trans
    (fz.update (Finset.mem_union_left _ (by change 256 ∈ Finset.range 258; decide)) 1)),ctl_landed land⟩
  change 13+(1+(29+j)+2) ≤ B+2*unit x+16*((wordsV v).length+1)
  omega

theorem push_active {x : Ctx} (kernel : RightKernel x) (nw : NodeWordsBound x.r) {σ : Node x.a.n}
    {m : Memory} (v : Vec x.a.n) (top : σ.top = .fresh) (frame : ActiveFrame x σ m)
    (sup : Except.ok v ∈ (shift x.a.S x.d).value.support) (back : Back x (answerWords wordsV (.ok v)) m) :
    ∃ u j, Steps x.w offsetReceive m u j ∧ j ≤ 4*unit x+16*(answerWords wordsV (.ok v)).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x (ActiveFrame x) (afterOffset x σ (.ok v)) u := by
  have k : VectorRun x σ v (2*unit x) := fun m => kernel σ v m frame.valid top sup
  have width := nw _ _ _ _ (offset_good x σ frame.valid top v sup).node
  obtain ⟨u,j,path,paid,fr,out⟩ := push_bounded v k width top frame sup back
  exact ⟨u,j,path,by omega,fr,out⟩

end LinftySVP.Layered.Main.Impl.Build
