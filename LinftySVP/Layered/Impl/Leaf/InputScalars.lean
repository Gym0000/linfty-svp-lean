import LinftySVP.Layered.Impl.Leaf.Wire
import LinftySVP.Layered.Impl.Leaf.Depth
import LinftySVP.Layered.Impl.Leaf.BoxParams

/-! The radius and proposal box are computed from the actual leaf packet.
The original packet and break survive the entire scalar setup. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InputScalars

open Algorithm Structured Model Kit ReduceBasis Parameters
open Implementation.T23ComputedDepth (valueWidth value_width)

def prepare : Text := .seq Wire.addresses (.seq Wire.readRationals
  (.seq Depth.code (.seq padCode (.seq halfCode radiusCode))))

def bound (a : Input) := payloadBits a + valueWidth a.n (payloadBits a)

theorem bound_le (a : Input) : bound a ≤ 12*payloadBits a := by
  let X := a.n+a.S+2
  have grow : (a.n+1)^6 ≤ X^256 :=
    (Nat.pow_le_pow_left (by dsimp [X]; omega : a.n+1 ≤ X) _).trans
      (Nat.pow_le_pow_right (by (dsimp [X]; omega)) (by decide))
  have p : 2000*(a.n+1)^6 ≤ payloadBits a := by
    have k := Nat.mul_le_mul (show 2000 ≤ 10^20 by decide) grow
    exact k.trans (by unfold payloadBits; dsimp [X] at k ⊢; omega)
  have pos : 1 ≤ (a.n+1)^6 := Nat.one_le_pow _ _ (by omega)
  unfold bound valueWidth depthSearchBound
  rw [Nat.mul_add]
  have hh : 5*(304*(a.n+1)^6) = 1520*(a.n+1)^6 := by ring
  rw [hh]
  omega

theorem wide {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    7*bound a+8 ≤ (w.env 0).width := by
  have B := bound_le a
  let T := a.n+a.S+payloadBits a+2
  have t : payloadBits a+1 ≤ T := by dsimp [T]; omega
  have coarse : 100*(payloadBits a+1) ≤ stdWidth a :=
    Nat.mul_le_mul_left _ (t.trans (Nat.le_self_pow (by decide : 6 ≠ 0) T))
  change _ ≤ w.width+addressBits (max w.hi 0)+2
  omega

theorem dim_word (a : Input) : bits (a.n : ℤ) ≤ payloadBits a := by
  have n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.n))
  change a.n.size ≤ payloadBits a
  unfold payloadBits bootstrapBits
  omega

theorem ell_words {a : Input} {d : GridData a.n} {c : Vec a.n}
    (words : (Request.leaf (a := a) d c).widthOK) : Rational.Width d.ell (payloadBits a) := by
  have sub (z : ℤ) (h : z ∈ wordsQ d.ell) :
      z ∈ (Request.leaf (a := a) d c).payload :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))
  exact ⟨words _ (sub _ (by simp [wordsQ])),words _ (sub _ (by simp [wordsQ]))⟩

theorem delta_words {a : Input} {d : GridData a.n} {c : Vec a.n}
    (words : (Request.leaf (a := a) d c).widthOK) : Rational.Width d.delta (payloadBits a) := by
  have sub (z : ℤ) (h : z ∈ wordsQ d.delta) :
      z ∈ (Request.leaf (a := a) d c).payload :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h))
  exact ⟨words _ (sub _ (by simp [wordsQ])),words _ (sub _ (by simp [wordsQ]))⟩

structure Ready (a : Input) (w : Window) (d : GridData a.n) (c : Vec a.n) (m : Memory) : Prop where
  packet : PacketData w (Request.leaf (a := a) d c).payload m
  dim : m 27 = a.n
  count : m 9 = 0
  nodes : m 84 = Q a.n
  scale : Rational.Pair m 67 d.ell
  delta : Rational.Pair m 48 d.delta
  radiusWords : Rational.Pair m 57 (radius d)
  radiusWidth : Rational.Width (radius d) (2*bound a+1)
  numerator : m 82 = widthNum a.n (treeDepth a.n)
  denominator : m 83 = widthDen a.n (treeDepth a.n)
  padded : m 124 = paddedNum a.n (treeDepth a.n)
  center : m 47 = halfSide d
  radix : m 46 = 2*halfSide d
  centerWidth : bits (halfSide d) ≤ 7*bound a+8
  widthNumWord : bits (widthNum a.n (treeDepth a.n) : ℤ) ≤ bound a
  paddedWord : bits (paddedNum a.n (treeDepth a.n) : ℤ) ≤ 5*bound a+7

def scratch : Finset ℕ := Finset.Icc 3 256

private theorem enlarge {w : Window} : scratch ⊆ footprint w := by
  intro i hi
  exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [scratch] at hi; omega))

theorem packet_keep {w : Window} {xs : List ℤ} {m u : Memory}
    (data : PacketData w xs m) (keep : SameOutside scratch m u) : PacketData w xs u := by
  have above := w.above
  exact ⟨(keep 0 (by decide)).trans data.base,(keep 1 (by decide)).trans data.brkReg,
    (keep 2 (by decide)).trans data.top,(keep 257 (by decide)).trans data.brk,
    data.room,(keep _ (by simp [scratch]; omega)).trans data.head,
    fun i hi => (keep _ (by simp [scratch]; omega)).trans (data.word i hi)⟩

theorem prepare_path {r a w d c m} (node : NodeAt r a d 0 c)
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload)
    (packet : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (startingDim : m 27 = a.n) (startingCount : m 9 = 0)
    (words : (Request.leaf d c : Request a .leaf).widthOK) :
    ∃ u k, Steps w prepare m u k ∧ k ≤ 100+9*treeDepth a.n+30*(2*bound a+1) ∧
      SameOutside (footprint w) m u ∧ Ready a w d c u ∧ u 74 = m 74 ∧ u 155 = m 155 := by
  let B := bound a
  have budget : 7*B+8 ≤ (w.env 0).width := wide fit.2
  have dpos : 0 < a.n := a.valid.1
  have p := packet.room
  rw [Wire.size] at p
  have top : Wire.node w a.n ≤ w.hi := by
    unfold Wire.node Wire.meshPtr Wire.scale Wire.basis
    omega
  have above := w.above
  have room : ctl < w.hi := by change 256 < w.hi; omega
  obtain ⟨addressed,af,aa⟩ := Wire.addresses_path packet.base startingDim top
  have field := Wire.fields (packet_keep packet (af.mono (by decide)))
  obtain ⟨read,rf,ell,delta⟩ := Wire.read_rationals_path aa field.scale field.mesh
    (ell_words words) (delta_words words) top (by dsimp [B,bound] at budget; omega)
  have dkeep := (rf.mono (by decide : Wire.ratWrites ⊆ scratch))
  have state := (af.mono (by decide : Wire.writes ⊆ scratch)).trans dkeep
  have dimension := (rf 27 (by decide)).trans ((af 27 (by decide)).trans startingDim)
  have db : valueWidth a.n (payloadBits a)+1 ≤ (w.env 0).width := by dsimp [B,bound] at budget; omega
  obtain ⟨u,deep,df,depth,nodes⟩ := Depth.path dimension (dim_word a) dpos room db
  have neg := (df 27 (by decide)).trans dimension
  have dh := treeDepth_eq a.n
  have vv := (value_width a.n (payloadBits a) (treeDepth a.n) (dim_word a) dh.le).2
  have bb : widthDen a.n (treeDepth a.n) ≤ widthNum a.n (treeDepth a.n) := by
    unfold widthDen widthNum
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by decide) _)
  have aW : bits (widthNum a.n (treeDepth a.n) : ℤ) ≤ B := vv.trans (by dsimp [B,bound]; omega)
  have bW : bits (widthDen a.n (treeDepth a.n) : ℤ) ≤ B := (cast_bits_le bb).trans aW
  have dw : bits (a.n : ℤ) ≤ B := (dim_word a).trans (by dsimp [B,bound]; omega)
  obtain ⟨pad,pf,padded,pw⟩ := pad_path neg depth.α depth.β dw aW bW room (by omega)
  have f (i : ℕ) (a : i ∉ padWrites) (b : i ∉ Depth.writes) :=
    (pf i a).trans (df i b)
  have scale : Rational.Pair _ 67 d.ell :=
    ⟨(f 67 (by decide) (by decide)).trans ell.num,(f 68 (by decide) (by decide)).trans ell.den⟩
  have mesh : Rational.Pair _ 48 d.delta :=
    ⟨(f 48 (by decide) (by decide)).trans delta.num,(f 49 (by decide) (by decide)).trans delta.den⟩
  have ew : Rational.Width d.ell B := by
    obtain ⟨p,q⟩ := ell_words words
    refine ⟨p.trans ?_,q.trans ?_⟩ <;> dsimp [B,bound] <;> omega
  have mw : Rational.Width d.delta B := by
    obtain ⟨p,q⟩ := delta_words words
    refine ⟨p.trans ?_,q.trans ?_⟩ <;> dsimp [B,bound] <;> omega
  obtain ⟨v,hbox,bf,center,radix,cw⟩ := half_path d padded ((pf 83 (by decide)).trans depth.β) scale mesh ew mw
    (padded ▸ pw) bW dpos (mesh_positive node).2 room budget
  have ell' : Rational.Pair v 67 d.ell :=
    ⟨(bf 67 (by decide)).trans scale.num,(bf 68 (by decide)).trans scale.den⟩
  have al := (bf 82 (by decide)).trans ((pf 82 (by decide)).trans depth.α)
  have be := (bf 83 (by decide)).trans ((pf 83 (by decide)).trans depth.β)
  obtain ⟨t,k,rs,rb,kf,radius,rw⟩ := radius_path d al be ell' aW bW ew dpos room (by omega)
  have ret := (((state.trans (df.mono (by decide))).trans (pf.mono (by decide))).trans
    (bf.mono (by decide))).trans (kf.mono (by decide))
  have before (i : ℕ) (h1 : i ∉ radiusWrites) (h2 : i ∉ halfWrites) (h3 : i ∉ padWrites) :
      t i = u i := ((kf i h1).trans (bf i h2)).trans (pf i h3)
  refine ⟨t,10+(7+((19+9*treeDepth a.n)+(9+(11+k)))),
    addressed.seq (read.seq (deep.seq (pad.seq (hbox.seq rs)))),?_,ret.mono enlarge,?_,?_,?_⟩
  · change k ≤ 42+30*(2*B+1) at rb
    change _ ≤ 100+9*treeDepth a.n+30*(2*B+1)
    omega
  · refine ⟨packet_keep packet ret,(before 27 (by decide) (by decide) (by decide)).trans neg,
      ?_,(before 84 (by decide) (by decide) (by decide)).trans nodes,
      ⟨(kf 67 (by decide)).trans ell'.num,(kf 68 (by decide)).trans ell'.den⟩,
      ⟨(kf 48 (by decide)).trans ((bf 48 (by decide)).trans mesh.num),
        (kf 49 (by decide)).trans ((bf 49 (by decide)).trans mesh.den)⟩,
      radius,rw,(kf 82 (by decide)).trans al,(kf 83 (by decide)).trans be,
      (kf 124 (by decide)).trans ((bf 124 (by decide)).trans padded),
      (kf 47 (by decide)).trans center,(kf 46 (by decide)).trans radix,center ▸ cw,aW,padded ▸ pw⟩
    exact (before 9 (by decide) (by decide) (by decide)).trans
      ((df 9 (by decide)).trans ((rf 9 (by decide)).trans ((af 9 (by decide)).trans startingCount)))
  · exact (before 74 (by decide) (by decide) (by decide)).trans
      ((df 74 (by decide)).trans ((rf 74 (by decide)).trans (af 74 (by decide))))
  · exact (before 155 (by decide) (by decide) (by decide)).trans
      ((df 155 (by decide)).trans ((rf 155 (by decide)).trans (af 155 (by decide))))

end LinftySVP.Layered.Main.Impl.Leaf.InputScalars
