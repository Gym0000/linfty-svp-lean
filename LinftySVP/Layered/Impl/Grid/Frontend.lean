import LinftySVP.Layered.Impl.Grid.MatrixCore
import LinftySVP.Layered.Impl.Grid.MeshChoice

/-! The original packet's whole deterministic prefix through mesh selection.
The original packet survives in both modes and the retry budget is retained
in the low bank for the subsequent draw. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Frontend
open Algorithm Structured Model Kit
open private InputLength.lengths from LinftySVP.Layered.Impl.Grid.InputLength
set_option maxRecDepth 10000

def code : Text := .seq Initial.code (.seq (block Machine.headers) MeshChoice.code)
def fuel (a : Input) := Initial.fuel a+17+MeshChoice.fuel a
def writes := Initial.writes ∪ (Headers.writes ∪ MeshChoice.writes)

private theorem mesh_fields {a : Input} {mode d w m u} (s : Headers.Fields (a := a) (mode := mode) (d := d) w m)
    (fr : SameOutside MeshChoice.writes m u) : Headers.Fields (a := a) (mode := mode) (d := d) w u :=
  ⟨(fr 174 (by decide)).trans s.attempts,(fr 175 (by decide)).trans s.zero,(fr 176 (by decide)).trans s.one,
   (fr 177 (by decide)).trans s.two,(fr 178 (by decide)).trans s.dim,(fr 179 (by decide)).trans s.square,
   (fr 180 (by decide)).trans s.modeWord,(fr 181 (by decide)).trans s.original,
   (fr 182 (by decide)).trans s.modulus,(fr 183 (by decide)).trans s.reduced,(fr 184 (by decide)).trans s.scale,
   (fr 187 (by decide)).trans s.start⟩

theorem run {r : Reduction} {a : Input} (j : Call r a) (w : Window) (fit : stdWidth a ≤ w.width)
    (m : Memory) (packet : PacketData w j.payload m) :
    ∃ u k, Gamma.Charge.Steps w (Gamma.Preparation.width a) code m u k ∧ k ≤ fuel a ∧
      SameOutside writes m u ∧ MatrixCore.Input j w u := by
  obtain ⟨v,i,size,fi,fs,s⟩ := Initial.run (a := a) (mode := j.mode) (d := j.data) fit packet
  obtain ⟨wSize,_,wCalls,_⟩ := Gamma.Preparation.scalar_bounds a
  obtain ⟨dim,sq⟩ := InputLength.lengths a
  have nw : a.n.size ≤ Gamma.Preparation.width a := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have sw : (a.n*a.n).size ≤ Gamma.Preparation.width a := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have tryValue := Implementation.ClosureThreshold.attempts_value a.n a.S
  have fits := Gamma.Preparation.width_fits a fit
  have tr : (attempts a.n a.S).size ≤ (w.env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((tryValue.trans (by omega)).trans fits)
  obtain ⟨head,fh,fields⟩ := Headers.run s nw sw (by omega) fits tr
  have ph := Headers.keepPacket s.packet fh
  have one := (fh 9 (by decide)).trans s.one
  have zero := (fh 10 (by decide)).trans s.zero
  have n := (fh 5 (by decide)).trans s.dim
  obtain ⟨u,l,mesh,fl,fm,md,mn⟩ := MeshChoice.run j w fit _ ph fields one zero n
  have keep := fm.mono (by decide : MeshChoice.writes ⊆ Gamma.Preparation.workBank)
  refine ⟨u,_,size.seq (head.seq mesh),by unfold fuel; omega,
    (fs.mono Finset.subset_union_left).trans ((fh.mono (Finset.subset_union_left.trans Finset.subset_union_right)).trans
      (fm.mono (Finset.subset_union_right.trans Finset.subset_union_right))),
    Gamma.Preparation.packet_keep ph keep,mesh_fields fields fm,
    (fm 9 (by decide)).trans one,(fm 10 (by decide)).trans zero,mn,md⟩

theorem paid (a : Input) {w : Window} (hw : stdWidth a ≤ w.width) (L : ℕ) :
    Gamma.Charge.unit w (Gamma.Preparation.width a) L * fuel a ≤ 3*w.unit L := by
  have i := Initial.paid a hw L
  have m := MeshChoice.paid a hw L
  have h := Gamma.Billing.body_fee a hw (k := 17) (by
    have e := Nat.pow_le_pow_left (Gamma.Preparation.scale_ge a) 2; omega) L
  unfold fuel
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem owned (w : Window) : writes ⊆ footprint w :=
  (by decide : writes ⊆ Finset.range 258).trans Finset.subset_union_left

end LinftySVP.Layered.Main.Impl.Grid.Frontend
