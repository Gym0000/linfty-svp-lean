import LinftySVP.Layered.Impl.Build.Depth
import LinftySVP.Layered.Impl.Merge.Addresses
import LinftySVP.Layered.Impl.Merge.InputSize

/-! Recover all static layout parameters from a non-root build packet. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open Merge.Words

private def initRegs : Ops := [.const 4 1,.const 12 0,.const 13 1,.const 14 2,.const 15 3,
  .add 40 0 13,.load 40 40,.add 11 40 12,.const 58 0]

def measureFrame : Text := .seq (block initRegs) (.seq readDepth (.seq Merge.Machine.inputSizeCode
    (.seq (Merge.Machine.power 42 15 40) Merge.Machine.addresses)))

private def temps : Finset ℕ := Finset.Ico 3 257

structure Measures (x : Ctx) (m : Memory) : Prop where
  dim : m 40 = x.a.n
  depth : m 27 = treeDepth x.a.n
  firstPageEnd : m 64 = (x.base+x.stride : ℕ)
  one : m 13 = 1
  two : m 14 = 2
  zero : m 12 = 0

private theorem init_path {w : Window} {m : Memory} {n : ℕ} (base : m 0 = w.ptr)
    (value : m (w.ptr+1) = n) (dim : n ≤ w.hi) (high : w.ptr+1 < w.hi) :
    let u := evalBlock initRegs m
    Steps w (block initRegs) m u 9 ∧ SameOutside temps m u ∧ u 4 = 1 ∧ u 12 = 0 ∧
      u 13 = 1 ∧ u 14 = 2 ∧ u 15 = 3 ∧ u 40 = n ∧ u 11 = n ∧ u 58 = 0 := by
  have above := w.above
  let tr : List Instruction := [.lit 4 1,.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,
    .add 40 0 13 w.ptr 1,.load 40 40 (w.ptr+1) n,.add 11 40 12 n 0,.lit 58 0]
  have ok : Merge.Words.valid w temps tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.value,
      Instruction.dest,Finsupp.update_apply,temps, *] <;> omega
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by (change 256 < _; omega)) ok
  change evalBlock initRegs m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]
  simp [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

private theorem matrix_prefix (x : Ctx) {m : Memory} (raw : PacketData x.w x.payload m) :
    m (x.w.ptr+1) = x.a.n ∧ Stored m (x.w.ptr+2) (Merge.InputSize.words x.a) := by
  let tail := gridWords x.d ++ [((x.k.val : ℕ) : ℤ)] ++ wordsV x.c
  have eqn : x.payload = (x.a.n : ℤ)::(Merge.InputSize.words x.a ++ tail) := by
    rw [Ctx.payload_eq,Ctx.common,Merge.InputSize.basis]; simp [tail,List.append_assoc]
  have data := raw.word
  rw [eqn] at data
  refine ⟨by simpa using data 0 (by simp),?_⟩
  intro i hi
  have here := data (i+1) (by simp; omega)
  simpa [List.getElem_append_left hi,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using here

private theorem stride_bounds (x : Ctx) : 3^x.a.n ≤ x.stride ∧ x.a.n+x.a.S+2 ≤ x.stride := by
  refine ⟨Nat.le_mul_of_pos_right _ (by (unfold pageFactor; positivity)),?_⟩
  have p : x.a.n+x.a.S+2 ≤ (x.a.n+x.a.S+2)^2048 := Nat.le_self_pow (by decide) _
  exact (p.trans (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^x.a.n))

theorem measures_path (x : Ctx) {m : Memory} (raw : PacketData x.w x.payload m) :
    ∃ z j, Steps x.w measureFrame m z j ∧ j ≤ 7*treeDepth x.a.n+34*x.a.S+5*x.a.n+118 ∧
      SameOutside (Finset.Ico 3 257) m z ∧ Measures x z := by
  have above := x.w.above
  have st := stride_bounds x
  have first : x.base+x.stride ≤ x.child.ptr := by
    rw [← x.slot_zero,← x.slot_succ, x.child_ptr]
    exact x.slot_mono (by omega)
  have childRoom := x.child_room
  have baseLow := x.base_low
  have dimSmall : x.a.n ≤ x.w.hi := by omega
  have sizeBound : x.a.S ≤ payloadBits x.a := by unfold payloadBits bootstrapBits; omega
  have sw := sizeBound.trans ((payload_fits_word x.a).trans (x.fits.2.trans
    (show x.w.width ≤ (x.w.env 0).width by simp [Window.env]; omega)))
  obtain ⟨dim,stored⟩ := matrix_prefix x raw
  obtain ⟨init,fi,one4,z12,o13,t14,t15,n40,n11,zero58⟩ := init_path raw.base dim dimSmall (by omega)
  let u := evalBlock initRegs m
  obtain ⟨v,k,depth,kd,fd,actualDepth⟩ := depth_path x u n11 one4
  let D : Finset ℕ := Finset.Ico 25 33 ∪ {256}
  have depthKeep (i) (h : i ∉ D) : v i = u i := fd i h
  have prev : SameOutside temps m v := fi.trans (fd.mono (by
    intro i hi; simp [temps] at *; omega))
  have input : Merge.Frame.Stored v (x.w.ptr+2) (Merge.InputSize.words x.a) := stored.keep
    (fun i lo _ => prev i (by simp [temps]; omega))
  have room : x.w.ptr+2+(Merge.InputSize.words x.a).length ≤ x.w.hi := by
    have rr := raw.room
    rw [Ctx.payload_eq,Ctx.common,Merge.InputSize.basis] at rr
    simp only [List.length_append,List.length_cons] at rr; omega
  obtain ⟨q,j,sz,sj,fs,size⟩ := Merge.InputSize.steps x.a v
    ((prev 0 (by decide)).trans raw.base) ((depthKeep 40 (by decide)).trans n40)
    ((depthKeep 12 (by decide)).trans z12) ((depthKeep 13 (by decide)).trans o13)
    ((depthKeep 14 (by decide)).trans t14) ((depthKeep 15 (by decide)).trans t15)
    input room (by omega) sw
  have sizes := prev.trans (fs.mono (show Merge.InputSize.writes ⊆ temps by decide))
  have same (i) (h : i ∉ Merge.InputSize.writes) (d : i ∉ D) : q i = u i :=
    (fs i h).trans (depthKeep i d)
  have wb (k) (hk : k ≤ x.a.n) : ((3 : ℕ)^k).size ≤ (x.w.env 0).width :=
    Merge.Rank.address_word x.w ((Nat.pow_le_pow_right (by decide : 0 < 3) hk).trans (st.1.trans (by omega)))
  obtain ⟨p,pow,fp,cap⟩ := Merge.Powers.dynamic (w := x.w) 42 15 40 3 x.a.n (by decide) (by decide)
    ((same 15 (by decide) (by decide)).trans t15) ((same 40 (by decide) (by decide)).trans n40)
    ((same 12 (by decide) (by decide)).trans z12) ((same 13 (by decide) (by decide)).trans o13)
    (by omega) dimSmall wb (Merge.Rank.address_word _ (by omega : 3 ≤ x.w.hi))
  have powers := sizes.trans (fp.mono (show {42,212,ctl} ⊆ temps by decide))
  have keep (i) (hp : i ∉ ({42,212,ctl} : Finset ℕ)) (hs : i ∉ Merge.InputSize.writes) (hd : i ∉ D) :
      p i = u i := (fp i hp).trans (same i hs hd)
  obtain ⟨z,l,addr,al,fa,locations⟩ := Merge.Addresses.steps (w := x.w) x.a p x.base 0
    ((keep 40 (by decide) (by decide) (by decide)).trans n40) ((fp 80 (by decide)).trans size) cap
    ((keep 58 (by decide) (by decide) (by decide)).trans zero58)
    ((keep 12 (by decide) (by decide) (by decide)).trans z12)
    ((keep 13 (by decide) (by decide) (by decide)).trans o13)
    ((keep 14 (by decide) (by decide) (by decide)).trans t14)
    ((powers 1 (by decide)).trans raw.brkReg) ((powers 257 (by decide)).trans raw.brk)
    (by omega) (show x.base+x.stride ≤ x.w.hi by omega) (Nat.zero_le _)
  have last (i) (ha : i ∉ Merge.Addresses.writes) (hp : i ∉ ({42,212,ctl} : Finset ℕ))
      (hs : i ∉ Merge.InputSize.writes) : z i = v i := (fa i ha).trans ((fp i hp).trans (fs i hs))
  refine ⟨z,_,init.seq (depth.seq (sz.seq (pow.seq addr))),?_,
    powers.trans (fa.mono (show Merge.Addresses.writes ⊆ temps by decide)),?_⟩
  · omega
  · refine ⟨(last 40 (by decide) (by decide) (by decide)).trans ((depthKeep 40 (by decide)).trans n40),
      (last 27 (by decide) (by decide) (by decide)).trans actualDepth,locations.child,?_,?_,?_⟩
    · exact (last 13 (by decide) (by decide) (by decide)).trans ((depthKeep 13 (by decide)).trans o13)
    · exact (last 14 (by decide) (by decide) (by decide)).trans ((depthKeep 14 (by decide)).trans t14)
    · exact (last 12 (by decide) (by decide) (by decide)).trans ((depthKeep 12 (by decide)).trans z12)

end LinftySVP.Layered.Main.Impl.Build
