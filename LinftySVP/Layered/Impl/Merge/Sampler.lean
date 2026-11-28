import LinftySVP.Layered.Impl.Kit
import LinftySVP.Layered.Pilot.CoordinateDraw

/-! Relocation of the counted bounded sampler into the high end of the C8
bank. Its own control cell is exactly 256. The modulus, width, repetition cap
and tagged result are ordinary fixed register addresses in the enclosing bank. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Sampler
open Algorithm Structured Model Kit Pilot

def register (r : CoordinateDraw.Reg) : Fin 256 := ⟨240+r.ctorIdx,by cases r <;> decide⟩
def core : Text := CoordinateDraw.source.text.rename register

def address : CoordinateDraw.Port → ℕ
  | .modulus => 49 | .width => 50 | .attempts => 47 | .output => 123

def params (a : Input) : CoordinateDraw.Params :=
  ⟨⟨240,address,0⟩,(q a.n).den,attempts a.n a.S,(q a.n).den_pos⟩

def port (a : Input) : Protocol :=
  ⟨ℕ × ℕ,ℤ,CoordinateDraw.pre (params a),CoordinateDraw.post (params a),
    CoordinateDraw.decode (params a),CoordinateDraw.model⟩

/-- One certificate for all placed limits. The model is exactly the signed
sample used by Model.uniform. Its bounds include the failed final trial. -/
def certificate (a : Input) : Certificate core (port a) where
  exec := CoordinateDraw.execution (params a) 0
  ceiling := CoordinateDraw.ops (q a.n).den (attempts a.n a.S)
  bounded s _ := by
    unfold CoordinateDraw.execution
    exact (LoopBlock.exec_bound _ s).trans_eq (CoordinateDraw.steps_eq _ _)

private theorem denominator_bound (a : Input) : (q a.n).den ≤ 2^(payloadBits a) := by
  have dvd : (q a.n).den ∣ 19^a.n*N a.n := by
    rw [q_integer_representation,div_eq_mul_inv]
    simpa only [Rat.den_natCast,Rat.inv_natCast_den_of_pos (q_denominator_pos a.n),Nat.one_mul] using
      Rat.mul_den_dvd ((40^a.n : ℕ) : ℚ) (((19^a.n*N a.n : ℕ) : ℚ)⁻¹)
  apply (Nat.le_of_dvd (q_denominator_pos a.n) dvd).trans ((q_denominator_bound _).trans _)
  apply Nat.pow_le_pow_right (by decide)
  have hh : Algorithm.h a.n ≤ hMajor a.n := h_polynomial a.n
  unfold payloadBits primeBits meshBits bootstrapBits
  omega

theorem width (a : Input) : (params a).W ≤ stdWidth a := by
  let B := payloadBits a+512
  let c := params a
  have root : c.top = 257 := rfl
  have dm : c.m ≤ 2^B := (denominator_bound a).trans (Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega))
  have width : c.k ≤ B := Nat.clog_le_of_le_pow dm
  have scale : c.r ≤ B := by
    have ra := Implementation.ClosureThreshold.attempts_value a.n a.S
    change attempts a.n a.S ≤ _
    apply ra.trans
    unfold B payloadBits bootstrapBits; omega
  have z := Nat.lt_two_pow_self (n := B)
  have large : 512 ≤ B := by dsimp [B]; omega
  have kpow : 2^c.k ≤ (2:ℕ)^B := Nat.pow_le_pow_right (by decide) width
  have cap : c.cap < 2^(B+4) := by
    rw [pow_add]; change c.top+c.m+c.r+c.k+4*2^c.k+8 < 2^B*16; omega
  have sw : c.W ≤ B+4 := Nat.size_le.mpr cap
  apply sw.trans
  change payloadBits a+512+4 ≤ 100*(a.n+a.S+payloadBits a+2)^6
  let t := a.n+a.S+payloadBits a+2
  have ht : 2 ≤ t := by dsimp [t]; omega
  have linear := Nat.le_self_pow (by decide : 6 ≠ 0) t
  have minpow : 64 ≤ t^6 := Nat.pow_le_pow_left ht 6
  change payloadBits a+512+4 ≤ 100*t^6
  have : payloadBits a ≤ t := by dsimp [t]; omega
  omega

private theorem execution_same (c : CoordinateDraw.Params) (L : ℕ) :
    CoordinateDraw.execution c L = CoordinateDraw.execution c 0 := by rfl

theorem contract (a : Input) (w : Window) (cells : 257 ≤ w.hi) (word : stdWidth a ≤ w.width) (L : ℕ) :
    Contract (certificate a) w L := by
  let c := params a
  have top : c.top = 257 := rfl
  have hw : c.W ≤ (w.env L).width := (width a).trans (word.trans (by simp [Window.env]; omega))
  have addr : addressBits (max c.top L) ≤ addressBits (max w.hi L) :=
    Nat.size_le_size (max_le_max_right L (top ▸ cells))
  have unit : c.unit L ≤ w.unit L := by
    change 1+3*addressBits (max c.top L)+(c.W+1)^2 ≤
      1+3*addressBits (max w.hi L)+((w.env L).width+1)^2
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2
    omega
  have placed := ((CoordinateDraw.refines c L).unit_mono unit).env_mono
    (d := w.env L) (show c.top ≤ w.hi by rw [top]; exact cells) hw
  rw [execution_same c L] at placed
  exact placed

/-- Signed zero is the exhausted sampler. Positive tags carry digit+1. -/
def decision (a : Input) (z : ℤ) : Answer Bool :=
  if 0 < z then .ok (decide (z.toNat-1 < (q a.n).num.natAbs)) else .error .random

theorem decision_law (a : Input) :
    (CoordinateDraw.model ((q a.n).den,attempts a.n a.S)).value.map (decision a) =
      (bernoulli (q a.n) (attempts a.n a.S)).value := by
  rw [Model.bernoulli,andThen,Comp.value_bind,uniform,value_mapC,
    CoordinateDraw.model_value _ _ (q a.n).den_pos,PMF.map_comp,PMF.bind_map,PMF.bind_map]
  unfold PMF.map
  congr 1
  funext o
  cases o with
  | none => simp [decision,CoordinateDraw.tag,Function.comp_def]
  | some i => simp [decision,CoordinateDraw.tag,Function.comp_def,i.isLt]

end LinftySVP.Layered.Main.Impl.Merge.Sampler
