import LinftySVP.Layered.Impl.Leaf.MeasuredDraw

/-! Bound the same scalar setup by the measured scale and mesh operands.
The wire envelope remains available for checking memory accesses. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredScalars

open Algorithm Structured Model Kit ReduceBasis Parameters
open InputScalars (Ready prepare packet_keep scratch ell_words delta_words dim_word)
open Implementation.T23ComputedDepth (valueWidth value_width)
open private InputScalars.enlarge from LinftySVP.Layered.Impl.Leaf.InputScalars
open private MeasuredDraw.depth_words from LinftySVP.Layered.Impl.Leaf.MeasuredDraw

def words (a : Input) := min (InputScalars.bound a) (MeasuredInput.amount a+MeasuredDraw.depthBits a)

def fuel (a : Input) := 100+9*treeDepth a.n+30*(2*words a+1)

private theorem wide {q : ℚ} {B C : ℕ} (x : Rational.Width q B) (y : Rational.Width q C) :
    Rational.Width q (min B C) := ⟨le_min x.num y.num,le_min x.den y.den⟩

theorem path {r a w d c m} (node : NodeAt r a d 0 c)
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload)
    (packet : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (startingDim : m 27 = a.n) (startingCount : m 9 = 0)
    (encoded : (Request.leaf d c : Request a .leaf).widthOK) :
    ∃ u k, Steps w prepare m u k ∧ k ≤ fuel a ∧
      SameOutside (footprint w) m u ∧ Ready a w d c u ∧ u 74 = m 74 ∧ u 155 = m 155 := by
  let B := words a
  let B₀ := InputScalars.bound a
  have narrow : B ≤ B₀ := min_le_left ..
  have oldBudget : 7*B₀+8 ≤ (w.env 0).width := InputScalars.wide fit.2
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
    (ell_words encoded) (delta_words encoded) top (by unfold B₀ InputScalars.bound at oldBudget; omega)
  have dkeep := (rf.mono (by decide : Wire.ratWrites ⊆ scratch))
  have state := (af.mono (by decide : Wire.writes ⊆ scratch)).trans dkeep
  have dimension := (rf 27 (by decide)).trans ((af 27 (by decide)).trans startingDim)
  have db : valueWidth a.n (payloadBits a)+1 ≤ (w.env 0).width := by unfold B₀ InputScalars.bound at oldBudget; omega
  obtain ⟨u,deep,df,depth,nodes⟩ := Depth.path dimension (dim_word a) dpos room db
  have neg := (df 27 (by decide)).trans dimension
  have dh := treeDepth_eq a.n
  have vv := (value_width a.n (payloadBits a) (treeDepth a.n) (dim_word a) dh.le).2
  have bb : widthDen a.n (treeDepth a.n) ≤ widthNum a.n (treeDepth a.n) := by
    unfold widthDen widthNum
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by decide) _)
  have a₀ : bits (widthNum a.n (treeDepth a.n) : ℤ) ≤ B₀ :=
    vv.trans (by unfold B₀ InputScalars.bound; omega)
  have deepWords := MeasuredDraw.depth_words a
  have aW : bits (widthNum a.n (treeDepth a.n) : ℤ) ≤ B :=
    le_min a₀ (deepWords.1.trans (Nat.le_add_left _ _))
  have bW : bits (widthDen a.n (treeDepth a.n) : ℤ) ≤ B :=
    le_min ((cast_bits_le bb).trans a₀) (deepWords.2.1.trans (Nat.le_add_left _ _))
  have dw : bits (a.n : ℤ) ≤ B := by
    apply le_min ((dim_word a).trans (Nat.le_add_right _ _))
    have p : bits (a.n : ℤ) ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
    have q : a.n ≤ MeasuredDraw.depthBits a := by
      have h : a.n ≤ a.X := by unfold Input.X; omega
      unfold MeasuredDraw.depthBits
      exact (h.trans (Nat.le_self_pow (by decide) _)).trans
        (Nat.le_mul_of_pos_left _ (by decide))
    omega
  obtain ⟨pad,pf,padded,pw⟩ := pad_path neg depth.α depth.β dw aW bW room (by omega)
  have f (i : ℕ) (a : i ∉ padWrites) (b : i ∉ Depth.writes) :=
    (pf i a).trans (df i b)
  have scale : Rational.Pair _ 67 d.ell :=
    ⟨(f 67 (by decide) (by decide)).trans ell.num,(f 68 (by decide) (by decide)).trans ell.den⟩
  have mesh : Rational.Pair _ 48 d.delta :=
    ⟨(f 48 (by decide) (by decide)).trans delta.num,(f 49 (by decide) (by decide)).trans delta.den⟩
  have widen : payloadBits a ≤ B₀ := Nat.le_add_right _ _
  have measured := MeasuredDraw.scalars node
  have ew : Rational.Width d.ell B :=
    wide (Budgets.widen (ell_words encoded) widen) (Budgets.widen measured.1 (Nat.le_add_right _ _))
  have mw : Rational.Width d.delta B :=
    wide (Budgets.widen (delta_words encoded) widen) (Budgets.widen measured.2 (Nat.le_add_right _ _))
  obtain ⟨v,hbox,bf,center,radix,cw⟩ := half_path d padded ((pf 83 (by decide)).trans depth.β) scale mesh ew mw
    (padded ▸ pw) bW dpos (mesh_positive node).2 room (by omega)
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
    addressed.seq (read.seq (deep.seq (pad.seq (hbox.seq rs)))),?_,ret.mono InputScalars.enlarge,?_,?_,?_⟩
  · change k ≤ 42+30*(2*B+1) at rb
    change _ ≤ 100+9*treeDepth a.n+30*(2*B+1)
    omega
  · refine ⟨packet_keep packet ret,(before 27 (by decide) (by decide) (by decide)).trans neg,
      ?_,(before 84 (by decide) (by decide) (by decide)).trans nodes,
      ⟨(kf 67 (by decide)).trans ell'.num,(kf 68 (by decide)).trans ell'.den⟩,
      ⟨(kf 48 (by decide)).trans ((bf 48 (by decide)).trans mesh.num),
        (kf 49 (by decide)).trans ((bf 49 (by decide)).trans mesh.den)⟩,
      radius,Budgets.widen rw (by omega),(kf 82 (by decide)).trans al,(kf 83 (by decide)).trans be,
      (kf 124 (by decide)).trans ((bf 124 (by decide)).trans padded),
      (kf 47 (by decide)).trans center,(kf 46 (by decide)).trans radix,center ▸ (cw.trans (by omega)),a₀,padded ▸ (pw.trans (by omega))⟩
    exact (before 9 (by decide) (by decide) (by decide)).trans
      ((df 9 (by decide)).trans ((rf 9 (by decide)).trans ((af 9 (by decide)).trans startingCount)))
  · exact (before 74 (by decide) (by decide) (by decide)).trans
      ((df 74 (by decide)).trans ((rf 74 (by decide)).trans (af 74 (by decide))))
  · exact (before 155 (by decide) (by decide) (by decide)).trans
      ((df 155 (by decide)).trans ((rf 155 (by decide)).trans (af 155 (by decide))))

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredScalars
