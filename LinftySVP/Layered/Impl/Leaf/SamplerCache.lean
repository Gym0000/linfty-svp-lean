import LinftySVP.Layered.Impl.Leaf.Budgets
import LinftySVP.Layered.Impl.Leaf.RegisterCopy

/-! The stable scalar bank survives each proposal and the list-limit call.
The rank sampler and retention sampler reload their own physical parameters. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.SamplerCache

open Algorithm Structured Model Kit ReduceBasis Pilot
open private retries_fit from LinftySVP.Layered.Impl.Prime.Original
open private SamplingSetup.threshold_width from LinftySVP.Layered.Impl.Leaf.SamplingSetup

structure Widths (a : Input) (d : GridData a.n) : Prop where
  modulus : bits (proposalModulus d : ℤ) ≤ Budgets.B a
  radix : bits ((2*halfSide d).toNat : ℤ) ≤ Budgets.B a
  half : bits (halfSide d) ≤ Budgets.B a
  radius : Rational.Width (Leaf.radius d) (Budgets.B a)
  retention : Rational.Width (Leaf.retention d) (2*Budgets.B a+2)
  delta : Rational.Width d.delta (Budgets.B a)

structure InBank (a : Input) (d : GridData a.n) (m : Memory) : Prop where
  bound : m 195 = proposalModulus d
  log : m 196 = Nat.clog 2 (proposalModulus d)
  tries : m 197 = attempts a.n a.S
  coin : Rational.Pair m 198 (Leaf.retention d)
  coinLog : m 200 = Nat.clog 2 (Leaf.retention d).den
  half : m 201 = halfSide d
  radix : m 202 = (2*halfSide d).toNat
  delta : Rational.Pair m 203 d.delta
  radius : Rational.Pair m 205 (Leaf.radius d)

def cells : Finset ℕ := Finset.Icc 195 206

theorem InBank.keep {a : Input} {d : GridData a.n} {m u : Memory}
    (s : InBank a d m) (read : ∀ i ∈ cells, u i = m i) : InBank a d u :=
  ⟨(read 195 (by decide)).trans s.bound,(read 196 (by decide)).trans s.log,(read 197 (by decide)).trans s.tries,
    ⟨(read 198 (by decide)).trans s.coin.num,(read 199 (by decide)).trans s.coin.den⟩,
    (read 200 (by decide)).trans s.coinLog,(read 201 (by decide)).trans s.half,(read 202 (by decide)).trans s.radix,
    ⟨(read 203 (by decide)).trans s.delta.num,(read 204 (by decide)).trans s.delta.den⟩,
    ⟨(read 205 (by decide)).trans s.radius.num,(read 206 (by decide)).trans s.radius.den⟩⟩

private def saveMoves : List RegisterCopy.Move :=
  [(195,30),(196,31),(197,32),(198,156),(199,157),(200,158),(201,47),(202,46),
    (203,48),(204,49),(205,57),(206,58)]

private def loadMoves : List RegisterCopy.Move :=
  [(30,195),(31,196),(32,197),(47,201),(46,202),(48,203),(49,204),(57,205),(58,206)]

private def coinMoves : List RegisterCopy.Move := [(128,198),(30,199),(31,200),(32,197)]

def save : Text := RegisterCopy.code saveMoves
def load : Text := RegisterCopy.code loadMoves
def coin : Text := RegisterCopy.code coinMoves
def saveWrites := RegisterCopy.writes saveMoves
def loadWrites := RegisterCopy.writes loadMoves
def coinWrites := RegisterCopy.writes coinMoves

private theorem width {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    2*Budgets.B a+3 ≤ (w.env 0).width := by
  let x := Budgets.X a
  have x2 : 2 ≤ x := by unfold x Budgets.X; omega
  have large : 8 ≤ x^3 := Nat.pow_le_pow_left x2 3
  have mul := Nat.mul_le_mul_right (x^3) (show 3 ≤ x^3 by omega)
  rw [← pow_add] at mul
  change 3*x^3 ≤ x^6 at mul
  change 100*x^6 ≤ w.width at fit
  change 2*(100*x^3)+3 ≤ w.width+addressBits (max w.hi 0)+2
  omega

theorem clog_word {m B : ℕ} (h : bits (m : ℤ) ≤ B) : bits (Nat.clog 2 m : ℤ) ≤ B :=
  (cast_bits_le (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m)).le)).trans h

private theorem draw_cap {m r B : ℕ} (pos : 0 < m) (lo : 9 ≤ B)
    (wm : bits (m : ℤ) ≤ B) (wr : bits (r : ℤ) ≤ B) :
    (Prime.Draw.params m r pos 0).W ≤ B+5 := by
  have mlt : m < 2^B := Nat.size_le.mp wm
  have rlt : r < 2^B := Nat.size_le.mp wr
  have k := Nat.clog_le_of_le_pow (b := 2) mlt.le
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) k
  have b := Nat.lt_two_pow_self (n := B)
  have nine : 512 ≤ (2:ℕ)^B := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  apply Nat.size_le.mpr
  change 257+m+r+Nat.clog 2 m+4*2^(Nat.clog 2 m)+8 < 2^(B+5)
  rw [pow_add]
  change _ < 2^B*32
  omega

private theorem width_slack (X : ℕ) (pos : 2 ≤ X) : 200*X^3+7 ≤ 100*X^6 := by
  have h : 8 ≤ X^3 := Nat.pow_le_pow_left pos 3
  have mul := Nat.mul_le_mul_right (X^3) (show 3 ≤ X^3 by omega)
  rw [← pow_add] at mul
  change 3*X^3 ≤ X^6 at mul
  omega

private theorem sample_lower (a : Input) : 9 ≤ 2*Budgets.B a+2 := by
  rw [← Budgets.basic]
  have x : 2 ≤ Budgets.X a := by unfold Budgets.X; omega
  have xd : 8 ≤ (Budgets.X a)^3 := Nat.pow_le_pow_left x 3
  omega

private theorem size_of_value {m B : ℕ} (size : m ≤ B) : bits (m : ℤ) ≤ 2*B+2 := by
  have mSize : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  change m.size ≤ _
  omega

private theorem attempts_bits (a : Input) : bits (attempts a.n a.S : ℤ) ≤ 2*Budgets.B a+2 :=
  size_of_value (B := Budgets.B a) ((Implementation.ClosureThreshold.attempts_value a.n a.S).trans
    ((SamplingSetup.threshold_width a).trans (Budgets.payload_le a)))

private theorem limit_bits (a : Input) : (2*Budgets.B a+2)+5 ≤ stdWidth a := by
  rw [← Budgets.basic]
  have h := width_slack (Budgets.X a) (by (unfold Budgets.X; omega))
  change 2*(100*(Budgets.X a)^3)+2+5 ≤ 100*(Budgets.X a)^6
  omega

theorem draw_width {a : Input} {w : Window} {m : ℕ} (pos : 0 < m) (fit : stdWidth a ≤ w.width)
    (wm : bits (m : ℤ) ≤ 2*Budgets.B a+2) :
    (Prime.Draw.params m (attempts a.n a.S) pos 0).W ≤ (w.env 0).width := by
  have mw : w.width ≤ (w.env 0).width := by
    change w.width ≤ w.width+addressBits (max w.hi 0)+2
    omega
  have base := draw_cap (r := attempts a.n a.S) pos (sample_lower a) wm (attempts_bits a)
  exact base.trans ((limit_bits a).trans (fit.trans mw))

theorem half_nonneg {r a d c} (node : NodeAt r a d 0 c) : 0 ≤ halfSide d := by
  obtain ⟨e,delta⟩ := mesh_positive node
  have radius := LeafProposalBound.leaf_width_pos (n := a.n) e (treeDepth a.n)
  have fat : 0 ≤ fmax a.n d.ell := by rw [fmax_default]; positivity
  change 0 ≤ ⌈(Leaf.radius d+fmax a.n d.ell)/d.delta⌉
  exact Int.ceil_nonneg (div_nonneg (by change 0 ≤ rationalWidth a.n d.ell (treeDepth a.n)+_; linarith) delta.le)

theorem coin_nonneg {n : ℕ} {d : GridData n} (h : 0 < ⌈proposals d⌉₊) :
    ((Leaf.retention d).num.natAbs : ℤ) = (Leaf.retention d).num := by
  have hp : 0 < proposals d := Nat.ceil_pos.mp h
  exact Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (div_nonneg hp.le (by positivity)))

private theorem room_of_packet {w : Window} {xs : List ℤ} {m : Memory}
    (h : PacketData w xs m) : ctl < w.hi := by change 256 < w.hi; have := h.room; have := w.above; omega

theorem save_path {r a w d c m} (cfg : SamplingSetup.Config a w d c m)
    (node : NodeAt r a d 0 c) (word : Widths a d) (fit : stdWidth a ≤ w.width) :
    ∃ u, Steps w save m u (1+saveMoves.length) ∧ SameOutside saveWrites m u ∧ InBank a d u := by
  have big := width fit
  have rad : m 46 = ((2*halfSide d).toNat : ℕ) :=
    cfg.radix.trans (Int.toNat_of_nonneg (mul_nonneg (by decide) (half_nonneg node))).symm
  have safety : ∀ p ∈ saveMoves, bits (m p.2.val) ≤ (w.env 0).width := by
    have w₂ := (clog_word word.modulus).trans (by omega : Budgets.B a ≤ (w.env 0).width)
    have w₃ := word.retention.num.trans (by omega : 2*Budgets.B a+2 ≤ (w.env 0).width)
    have w₅ := (clog_word word.retention.den).trans (by omega : 2*Budgets.B a+2 ≤ (w.env 0).width)
    have r₁ : m 157 = ((retention d).den : ℤ) := cfg.retention.den
    intro p h
    simp only [saveMoves,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact cfg.draw.modulus ▸ (word.modulus.trans (by omega : Budgets.B a ≤ (w.env 0).width))
    exact cfg.draw.width ▸ w₂
    exact cfg.draw.attempts ▸ (retries_fit a w fit)
    exact cfg.retention.num ▸ w₃
    exact r₁ ▸ (word.retention.den.trans (by omega : 2*Budgets.B a+2 ≤ (w.env 0).width))
    exact cfg.retentionWidth ▸ w₅
    exact cfg.center ▸ (word.half.trans (by omega : Budgets.B a ≤ (w.env 0).width))
    exact rad ▸ (word.radix.trans (by omega : Budgets.B a ≤ (w.env 0).width))
    exact cfg.delta.num ▸ (word.delta.num.trans (by omega : Budgets.B a ≤ (w.env 0).width))
    exact cfg.delta.den ▸ (word.delta.den.trans (by omega : Budgets.B a ≤ (w.env 0).width))
    exact cfg.radius.num ▸ (word.radius.num.trans (by omega : Budgets.B a ≤ (w.env 0).width))
    exact cfg.radius.den ▸ (word.radius.den.trans (by omega : Budgets.B a ≤ (w.env 0).width))
  obtain ⟨u,trace,frame,out⟩ := RegisterCopy.path saveMoves
    ⟨by intro p hp; simp only [saveMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide,
      by decide,by decide⟩
    (room_of_packet cfg.packet) safety
  refine ⟨u,trace,frame,?_⟩
  exact ⟨(out (195,30) (by decide)).trans cfg.draw.modulus,(out (196,31) (by decide)).trans cfg.draw.width,
    (out (197,32) (by decide)).trans cfg.draw.attempts,
    ⟨(out (198,156) (by decide)).trans cfg.retention.num,(out (199,157) (by decide)).trans cfg.retention.den⟩,
    (out (200,158) (by decide)).trans cfg.retentionWidth,(out (201,47) (by decide)).trans cfg.center,
    (out (202,46) (by decide)).trans rad,
    ⟨(out (203,48) (by decide)).trans cfg.delta.num,(out (204,49) (by decide)).trans cfg.delta.den⟩,
    ⟨(out (205,57) (by decide)).trans cfg.radius.num,(out (206,58) (by decide)).trans cfg.radius.den⟩⟩

theorem load_path {a w d m} (cfg : InBank a d m) (word : Widths a d) (room : ctl < w.hi)
    (fit : stdWidth a ≤ w.width) :
    ∃ u, Steps w load m u (1+loadMoves.length) ∧ SameOutside loadWrites m u ∧
      Sampling.Args (proposalModulus d) (attempts a.n a.S) u ∧ Displacement.Values d u := by
  have high : Budgets.B a ≤ (w.env 0).width := by have := width fit; omega
  have safety : ∀ p ∈ loadMoves, bits (m p.2.val) ≤ (w.env 0).width := by
    intro p h
    simp only [loadMoves,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact cfg.bound ▸ word.modulus.trans high
    exact cfg.log ▸ (clog_word word.modulus).trans high
    exact cfg.tries ▸ retries_fit a w fit
    exact cfg.half ▸ word.half.trans high
    exact cfg.radix ▸ word.radix.trans high
    exact cfg.delta.num ▸ word.delta.num.trans high
    exact cfg.delta.den ▸ word.delta.den.trans high
    exact cfg.radius.num ▸ word.radius.num.trans high
    exact cfg.radius.den ▸ word.radius.den.trans high
  obtain ⟨u,trace,frame,out⟩ := RegisterCopy.path loadMoves
    ⟨by intro p hp; simp only [loadMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide,
      by decide,by decide⟩ room safety
  exact ⟨u,trace,frame,⟨(out (30,195) (by decide)).trans cfg.bound,(out (31,196) (by decide)).trans cfg.log,
    (out (32,197) (by decide)).trans cfg.tries⟩,
    ⟨(out (46,202) (by decide)).trans cfg.radix,(out (47,201) (by decide)).trans cfg.half,
      ⟨(out (48,203) (by decide)).trans cfg.delta.num,(out (49,204) (by decide)).trans cfg.delta.den⟩,
      ⟨(out (57,205) (by decide)).trans cfg.radius.num,(out (58,206) (by decide)).trans cfg.radius.den⟩⟩⟩

theorem coin_path {a w d m} (cfg : InBank a d m) (word : Widths a d) (room : ctl < w.hi)
    (count : 0 < ⌈proposals d⌉₊) (fit : stdWidth a ≤ w.width) :
    ∃ u, Steps w coin m u (1+coinMoves.length) ∧ SameOutside coinWrites m u ∧
      Sampling.Args (Leaf.retention d).den (attempts a.n a.S) u ∧
      u 128 = ((Leaf.retention d).num.natAbs : ℕ) ∧ bits (u 128) ≤ 2*Budgets.B a+2 := by
  have high : 2*Budgets.B a+2 ≤ (w.env 0).width := by have := width fit; omega
  have safety : ∀ p ∈ coinMoves, bits (m p.2.val) ≤ (w.env 0).width := by
    intro p h
    simp only [coinMoves,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    exact cfg.coin.num ▸ word.retention.num.trans high
    exact cfg.coin.den ▸ word.retention.den.trans high
    exact cfg.coinLog ▸ (clog_word word.retention.den).trans high
    exact cfg.tries ▸ retries_fit a w fit
  obtain ⟨u,trace,frame,out⟩ := RegisterCopy.path coinMoves
    ⟨by intro p hp; simp only [coinMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl <;> decide,
      by decide,by decide⟩ room safety
  have num := (out (128,198) (by decide)).trans cfg.coin.num
  exact ⟨u,trace,frame,⟨(out (30,199) (by decide)).trans cfg.coin.den,
    (out (31,200) (by decide)).trans cfg.coinLog,(out (32,197) (by decide)).trans cfg.tries⟩,
    num.trans (coin_nonneg count).symm,num ▸ word.retention.num⟩

theorem uniform_support {M r : ℕ} {out : Answer ℕ} (h : out ∈ (uniform M r).value.support) :
    (∃ k < M, out = .ok k) ∨ out = .error .random := by
  rw [Draw.uniform_value] at h
  obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  unfold Draw.decodeUniform
  split
  · exact Or.inl ⟨_,‹0 < z ∧ z.toNat-1 < M›.2,rfl⟩
  · exact Or.inr rfl

end LinftySVP.Layered.Main.Impl.Leaf.SamplerCache
