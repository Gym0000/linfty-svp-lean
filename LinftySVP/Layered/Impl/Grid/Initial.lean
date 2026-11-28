import LinftySVP.Layered.Impl.Grid.InputLength
import LinftySVP.Layered.Impl.Gamma.Billing

namespace LinftySVP.Layered.Main.Impl.Grid.Initial
open Algorithm Structured Model Kit

def restore : Ops := [.sub 0 0 9]
def code : Text := .seq (block Machine.entry) (.seq Gamma.InputSize.code (.seq (block restore) Gamma.Attempt.code))
def writes := Finset.Icc 0 256
def fuel (a : Input) := 20*a.S+40+100*(Gamma.Preparation.width a+20)

structure Ready {a : Input} {mode d} (w : Window) (m : Memory) : Prop where
  packet : PacketData w (Layout.payload a.B mode d) m
  one : m 9=1
  zero : m 10=0
  dim : m 5=a.n
  tries : m 68=attempts a.n a.S

private theorem read_room {a : Input} {mode d w m} (p : PacketData w (Layout.payload a.B mode d) m) :
    w.ptr+3+(Gamma.InputSize.fractionWords a.B).length ≤ w.hi := by
  have aB : wordsB a.B = (a.n:ℤ)::Gamma.InputSize.fractionWords a.B := rfl
  have cap := p.room
  simp only [Layout.payload,aB,List.length_append,List.length_cons,List.length_nil] at cap
  omega

private theorem put_back {w : Window} {m : Memory} {B : ℕ} (cap : w.ptr+1 ≤ w.hi)
    (base : m 0=(w.ptr+1:ℕ)) (one : m 9=1) :
    let u := evalBlock restore m
    Gamma.Charge.Steps w B (block restore) m u 1 ∧ SameOutside {0} m u ∧ u 0=w.ptr := by
  have above := w.above
  have w0 : bits ((w.ptr:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact ReduceBasis.addressWidth cap
  have w1 : bits 1 ≤ (w.env 0).width := ReduceBasis.addressWidth (show 1 ≤ w.hi by omega)
  have addr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_⟩
  · simp [restore,safeBlock,safeOp,Named.Op.lower,addr,Op.instruction,memoryAddresses,operands,base,one,w0,w1]; omega
  · simp [restore,Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,Named.Op.lower,Op.instruction]
  · simp [restore,writesIn,Named.Op.lower,addr,Op.writeAddress]
  · simp [restore,evalBlock,Named.Op.lower,addr,Op.eval,base,one]

theorem size_pos (a : Input) : 0 < a.S := by
  change 0 < inputSize a.B
  rw [Gamma.InputSize.size_eq]
  positivity

theorem run {a : Input} {mode d} {w : Window} {m : Memory} (fit : stdWidth a ≤ w.width)
    (packet : PacketData w (Layout.payload a.B mode d) m) :
    ∃ u k, Gamma.Charge.Steps w (Gamma.Preparation.width a) code m u k ∧ k ≤ fuel a ∧
      SameOutside writes m u ∧ Ready (a := a) (mode := mode) (d := d) w u := by
  let B := Gamma.Preparation.width a
  have cap := read_room packet
  have above := w.above
  have wide := Gamma.Preparation.width_fits a fit
  obtain ⟨size,rootW,attemptW,depthW⟩ := Gamma.Preparation.scalar_bounds a
  have pos := size_pos a
  obtain ⟨start,fs,input⟩ := InputLength.entry (a := a) (mode := mode) (d := d) packet (Layout.read a.B d packet) size wide
  obtain ⟨v,i,sz,si,vs,S⟩ := InputLength.scan_run input cap size wide
  have b0 := (vs 0 (by decide)).trans input.shifted
  have b9 := (vs 9 (by decide)).trans input.one
  obtain ⟨back,fb,bp⟩ := put_back (B := B) (by omega : w.ptr+1 ≤ w.hi) b0 b9
  have dt := (fb 5 (by decide)).trans ((vs 5 (by decide)).trans input.dim)
  have o := (fb 9 (by decide)).trans b9
  have z := (fb 10 (by decide)).trans ((vs 10 (by decide)).trans input.zero)
  obtain ⟨u,j,tries,ji,ff,att⟩ := Gamma.Attempt.run a.valid.1 pos (by omega) wide depthW rootW attemptW
    dt ((fb 69 (by decide)).trans S) o z
  have ef : InputLength.entryWrites ⊆ writes := by decide
  have sf : Gamma.InputSize.writes ⊆ writes := by decide
  have tf : Gamma.Attempt.writes ⊆ writes := by intro i hi; simp [Gamma.Attempt.writes,writes] at hi ⊢; omega
  have full := (fs.mono ef).trans ((vs.mono sf).trans ((fb.mono (by decide : ({0}:Finset ℕ) ⊆ writes)).trans (ff.mono tf)))
  have preserve (r : ℕ) (lo : 256 < r) := full r (by simp [writes]; omega)
  have br : u 1=257 := (ff 1 (by decide)).trans ((fb 1 (by decide)).trans ((vs 1 (by decide)).trans
    ((fs 1 (by decide)).trans packet.brkReg)))
  have top := (ff 2 (by decide)).trans ((fb 2 (by decide)).trans ((vs 2 (by decide)).trans
    ((fs 2 (by decide)).trans packet.top)))
  refine ⟨u,_,start.seq (sz.seq (back.seq tries)),by unfold fuel; omega,full,?_,(ff 9 (by decide)).trans o,
    (ff 10 (by decide)).trans z,(ff 5 (by decide)).trans dt,att⟩
  exact ⟨(ff 0 (by decide)).trans bp,br,top,(preserve 257 (by decide)).trans packet.brk,packet.room,
    (preserve _ (by omega)).trans packet.head,fun i hi => (preserve _ (by omega)).trans (packet.word i hi)⟩

theorem paid (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) (L : ℕ) :
    Gamma.Charge.unit w (Gamma.Preparation.width a) L * fuel a ≤ w.unit L := by
  apply Gamma.Billing.body_fee a fit
  let X := Gamma.Preparation.scale a
  have le : a.S ≤ X := by dsimp [X,Gamma.Preparation.scale]; omega
  have size : X ≤ X^2 := Nat.le_self_pow (by decide) _
  have lim : 10^2 ≤ X^2 := Nat.pow_le_pow_left (Gamma.Preparation.scale_ge a) 2
  change 20*a.S+40+100*(4*X^2+20) ≤ 1000*X^2
  omega

end LinftySVP.Layered.Main.Impl.Grid.Initial
