import LinftySVP.Layered.Impl.ReduceBasis.PlacementsShort
import LinftySVP.Layered.Proofs.C5.WidthsExplicitProjection

/-! Quantitative storage for the canonical shortVia outer frame and its
entire reserved history. The bounds leave room for nested workspaces. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5
open C5.Widths

theorem payload_linear_power (a : Input) : payloadBits a ≤ (2*(a.n+a.S+2))^256 := by
  let x := a.n+a.S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hn : a.n ≤ x := by dsimp [x]; omega
  have hs : a.S ≤ x := by dsimp [x]; omega
  have hn1 : a.n+1 ≤ x := by dsimp [x]; omega
  have hn2 : a.n+2 ≤ x := by dsimp [x]; omega
  have hns : a.n+a.S+1 ≤ x := by dsimp [x]; omega
  let c := 2*x+312*x^4+14+54*x^7*(4*x^3+12)
  let p := (2*(x*x+x*x)+4*(x*(x+1)+1)+3)+19*x+x*c+36*(8*32^14*x^94)+24
  let b := x+x+10000000*x^6+(54*x^7+1)+c
  let g := 2*(p+x+c+(304*x^6+1)*(4*x^3+19+23*(304*x^6)+c)+10*x)+17
  have hc : candidateEncodingBound a.B ≤ c := by
    dsimp [candidateEncodingBound,c]
    gcongr
  have hp : primeBits a ≤ p := by
    dsimp [primeBits,determinantEncodingBound,hMajor,p]
    gcongr
  have hg : meshBits a ≤ g := by
    dsimp [meshBits,depthSearchBound,g]
    gcongr
  have hb' : bootstrapBits a.n a.S ≤ b := by
    dsimp [bootstrapBits,scaleCountBound,Implementation.ClosureThreshold.width,
      Implementation.ClosureThreshold.argument,b,c]
    gcongr
  calc
    payloadBits a ≤ b+p+g+(6*x+7)+10^20*x^256 := by
      unfold payloadBits
      gcongr
    _ ≤ x^256+10^20*x^256 := by
      apply Nat.add_le_add_right
      dsimp [b,p,g,c]
      c5_matrix_bound hx
    _ ≤ (2*x)^256 := by
      rw [mul_pow,←one_add_mul]
      exact Nat.mul_le_mul_right _ (by norm_num)

theorem scale_linear (a : Input) : scale a ≤ 2*(a.n+a.S+2) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
  exact (show (scale a)^256 ≤ payloadBits a from
    Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide : 256 ≠ 0))).trans (payload_linear_power a)


theorem scale_upper (a : Input) : scale a ≤ (a.n+a.S+2)^2 :=
  (scale_linear a).trans (by nlinarith [sq_nonneg (a.n+a.S)])

theorem outerStorage {m d} (B : Mat m d) (fp : ℕ) (hd : 64 ≤ d)
    (rank : FasterSVP.GDD26.FullColRank B) (hf : 257 < fp) :
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B (blockLength d)) fp hf
    l.work+96 ≤ fp + (192 + 10*(m+d+1)^2 +
      ((6*width B*width B+2)*(d+3)+1)*(5+(1+2*m)*d)) := by
  have hk := (C5.block_range hd).2.2
  let N := SlidePort.Entry.shortVia.slots (Top.shortArgs B)
  have mul := Nat.mul_le_mul_right (5+(1+2*m)*d) (Top.shortSlotsBound B hd rank)
  change N*(5+(1+2*m)*d) ≤ _ at mul
  dsimp only [SlideShort.Layout.work,SlideShort.Layout.hp,SlideShort.Layout.cp,
    SlideShort.canonical,SlideOracleV2.shortArgs,SlidePort.scratchBase,SlidePort.dataBase,
    SlidePort.descBase,SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,
    SlidePort.basisBase,SlideCalls.frameWords]
  rw [(Top.squareRoom d)]
  simp only [SlidePort.Entry.maxRank,max_eq_left hk]
  change fp+96+2*(m*d)+2*(d*d)+d+2*(d*d)+5*N+N*((1+2*m)*d)+
    2*(d*d)+2*(m*d)+2*(m*blockLength d)+96 ≤ _
  nlinarith

theorem outer_offset {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B (blockLength (a.n-j.val))) fp high
    l.work+96 ≤ fp+(a.n+a.S+2)^1900 := by
  let x := a.n+a.S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  let B := Top.projectedBlock (rounds A j.val).out j
  have bw : width B ≤ x^924 := (projected_power reachable j).trans (by
    simpa only [←pow_mul] using (Nat.pow_le_pow_left (scale_upper a) 462))
  have bound := outerStorage B fp large (projected_rank reachable j) high
  have poly : 192+10*(a.n+(a.n-j.val)+1)^2+
      ((6*width B*width B+2)*((a.n-j.val)+3)+1)*(5+(1+2*a.n)*(a.n-j.val)) ≤ x^1900 := by
    calc
      _ ≤ 192+10*(x+x+1)^2+((6*x^924*x^924+2)*(x+3)+1)*(5+(1+2*x)*x) := by
        gcongr <;> omega
      _ ≤ _ := by c5_matrix_bound hx
  exact bound.trans (Nat.add_le_add_left poly fp)

theorem outer_in_page {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B (blockLength (a.n-j.val))) fp high
    l.work+96 ≤ fp + page a.n a.S := by
  have wide : (a.n+a.S+2)^1900 ≤ (a.n+a.S+2)^2048 := Nat.pow_le_pow_right (by omega) (by decide)
  have base : (a.n+a.S+2)^2048 ≤ page a.n a.S :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^a.n))
  exact (outer_offset reachable j large fp high).trans (Nat.add_le_add_left (wide.trans base) fp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
