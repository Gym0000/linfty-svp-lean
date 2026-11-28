import LinftySVP.Layered.Impl.Terminal.Query
import LinftySVP.Layered.Impl.Merge.HeightSetup
import LinftySVP.Layered.Impl.Merge.InputSize
import LinftySVP.Layered.Impl.Merge.WireFacts
import LinftySVP.Layered.Impl.Merge.StartBank

/-! Read the original matrix prefix and evaluate the input-dependent scalars
of the first terminal query. The caller's heap and the spill pointer survive
the scans, including their compiler control transfers. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit
abbrev priceInputs : List Text :=
  [block Merge.Machine.constants,Merge.Machine.inputSizeCode,Merge.Machine.height,
    Merge.Machine.power 42 15 40]

def inputWrites : Finset ℕ := {12,13,14,15,42,80,81,82,83,84,85,86,87,88,89,212,213,215,216,ctl}

structure Inputs (a : Input) (m : Memory) : Prop where
  dim : m 40 = a.n
  size : m 80 = a.S
  spaceFactor : m 42 = (3^a.n : ℕ)
  tree : m 88 = (Q a.n : ℕ)
  precision : m 89 = (2^h a.n : ℕ)
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2
  three : m 15 = 3

theorem matrix_words {a : Input} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m) :
    Merge.Frame.Stored m (w.ptr+2) (Merge.InputSize.words a) := by
  intro i hi
  have head := Merge.InputSize.basis a
  simpa [Request.payload,head,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
    List.getElem_append_left,hi] using data.word (1+i) (by simp [Request.payload,head]; omega)

private theorem constants {w : Window} {m : Memory} (room : 256 < w.hi) :
    let u := evalBlock Merge.Machine.constants m
    Steps w (block Merge.Machine.constants) m u 4 ∧ SameOutside ({12,13,14,15} : Finset ℕ) m u ∧
      u 12=0 ∧ u 13=1 ∧ u 14=2 ∧ u 15=3 := by
  let tr : List Merge.Words.Instruction := [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3]
  have valid : Merge.Words.valid w {12,13,14,15} tr m := by
    simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.dest]; omega
  obtain ⟨safe,touched,eqn⟩ := Merge.Words.trace (show ctl < w.hi from room) valid
  change safeBlock w Merge.Machine.constants m at safe
  change writesIn {12,13,14,15} Merge.Machine.constants m at touched
  change evalBlock Merge.Machine.constants m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  rw [eqn]
  simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply]

theorem page_factors (n S : ℕ) : 3^n ≤ page n S ∧ 2^n ≤ page n S := by
  have cap : 3^n ≤ page n S := Nat.le_mul_of_pos_right _ (by (unfold pageFactor; positivity))
  exact ⟨cap,(Nat.pow_le_pow_left (by decide) _).trans cap⟩

theorem inputs_path {a : Input} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (dim : m 40 = a.n) :
    ∃ u k, Steps w (Machine.seqs priceInputs) m u k ∧
      k ≤ 34*a.S+7*computedDepth a.n+5*h a.n+5*a.n+95 ∧
      SameOutside inputWrites m u ∧ Inputs a u := by
  have above := w.above
  have cap := data.room
  have reg : 256 < w.hi := by omega
  have nfit : a.n ≤ w.hi := by
    have layout := (Packet.read data).room
    unfold Packet.bestPtr Packet.rightPtr Packet.leftPtr at layout
    omega
  let v := evalBlock Merge.Machine.constants m
  obtain ⟨start,f₀,zero,one,two,three⟩ := constants (m := m) reg
  have pkt := Merge.StartBank.packet data (f₀.mono (by decide : {12,13,14,15} ⊆ Merge.StartBank.writes))
  have aroom : w.ptr+2+(Merge.InputSize.words a).length ≤ w.hi := by
    simp only [Request.payload,Merge.InputSize.basis,List.length_append,List.length_cons] at cap
    omega
  have bounds := Merge.WireFacts.size_bounds a (by decide : 0 < 8) sz
  have d₀ := (f₀ 40 (by decide)).trans dim
  obtain ⟨t,i,size,ci,f₁,S⟩ := Merge.InputSize.steps a v pkt.base d₀ zero one two three
    (matrix_words pkt) aroom bounds.1 bounds.2
  have keep (q : ℕ) (h : q ∉ Merge.InputSize.writes) := f₁ q h
  obtain ⟨v',j,height,cj,f₂,Qv,Hv⟩ := Merge.Height.steps a t sz ((keep 40 (by decide)).trans d₀)
    ((keep 12 (by decide)).trans zero) ((keep 13 (by decide)).trans one) ((keep 14 (by decide)).trans two) reg
  have same := f₁.union_trans f₂
  have fit3 : 3^a.n ≤ w.hi := (page_factors a.n a.S).1.trans (by (have := sz.1; omega))
  obtain ⟨u,power,f₃,pow⟩ := Merge.Powers.dynamic (w := w) 42 15 40 3 a.n (by decide) (by decide)
    ((same 15 (by decide)).trans three) ((same 40 (by decide)).trans d₀)
    ((same 12 (by decide)).trans zero) ((same 13 (by decide)).trans one) reg nfit
    (fun k hk => Merge.Rank.address_word w ((Nat.pow_le_pow_right (by decide : 0 < 3) hk).trans fit3))
    (Merge.Rank.address_word w (show 3 ≤ w.hi by omega))
  have rest := same.union_trans f₃
  refine ⟨_,_,start.seq (size.seq (height.seq (power.seq (Steps.skip w u)))),by omega,
    (f₀.union_trans rest).mono (by decide),⟨(rest 40 (by decide)).trans d₀,
    (f₃ 80 (by decide)).trans ((f₂ 80 (by decide)).trans S),pow,
    (f₃ 88 (by decide)).trans Qv,(f₃ 89 (by decide)).trans Hv,(rest 12 (by decide)).trans zero,
    (rest 13 (by decide)).trans one,(rest 14 (by decide)).trans two,(rest 15 (by decide)).trans three⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
