import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRun
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageChildren
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicHeapPageV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideShort

theorem shortCells_poly (m d W : ℕ) :
    shortCells m d W ≤ 3^d * (1152 * (m+d+2)^3 * (W+2)) := by
  let x := m+d+2
  have e : (2:ℕ)^(half d) ≤ 3^d :=
    (Nat.pow_le_pow_left (by decide : 2≤3) _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold half; omega))
  have one : 1 ≤ (3:ℕ)^d := Nat.one_le_pow _ _ (by decide)
  have xx : x^2 ≤ x^3 := Nat.pow_le_pow_right (by dsimp [x]; omega) (by decide)
  calc
    _ ≤ (1088*3^d)*x^3*(W+2) + (64*3^d)*x^3*(W+2) := by
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul (by omega) xx).trans (Nat.le_mul_of_pos_right _ (by omega))
      · gcongr
        omega
    _ = _ := by dsimp only [x]; ring

theorem shortWords_poly (m d W : ℕ) :
    shortWords m d W ≤ 1*(m+d+2)^256*(W+2)^1 := by simp [shortWords]

def shortPolynomial : ShortPage.ChildPolynomial shortCells shortWords where
  spaceConst := 1152
  spaceDim := 3
  spaceWidth := 1
  wordConst := 1
  wordDim := 256
  wordWidth := 1
  spaceLaw := by simpa only [pow_one] using shortCells_poly
  wordLaw := shortWords_poly
  spaceDegree := by decide
  wordDegree := by decide

theorem short_rounds_bound {m d} (D : Mat m d) (ad : SlideOracleV2.Admissible D) :
    SlideHistory.rounds D (half d) ≤ 6*width D*d+2 := by
  obtain ⟨n,_,eq,cap⟩ := SlideVolume.prefixInteger D ad.independent (Nat.sub_le d (half d))
  have sz := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
  unfold SlideHistory.rounds
  rw [eq,Rat.num_natCast,Int.natAbs_natCast]
  omega

/-- Charge the reserved history before any workspace at the end of this layout. -/
theorem short_layout_room {m d} (D : Mat m d) (child : ℕ) (high : 257 < child)
    (ad : SlideOracleV2.Admissible D) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    l.work + 672 + 100*(m+d+2)^2 + 64*2^(half d)*(m+d+2)^2 ≤ (shortBudget child D).top := by
  intro l
  let W := width D
  let slots := SlidePort.Entry.shortVia.slots (Mapped.shortArgs D)
  obtain ⟨count,ranks⟩ := ConditionProgram.half_slots D
  have n : slots ≤ 3*(6*W*d+2)+1 := by
    dsimp only [slots]; rw [count]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (short_rounds_bound D ad)) _
  have k : half d ≤ d := by unfold half; omega
  have work : l.work = child + 96 + 4*(m*d) + 6*(d*d) + d +
      slots*(5+(1+2*m)*d) + 2*(m*(half d)) := by
    dsimp only [l,Layout.work,Layout.hp,Layout.cp,canonical,SlidePort.scratchBase,SlidePort.dataBase,
      SlidePort.descBase,SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase]
    rw [ranks,(Top.squareRoom d)]
    change child+96+2*(m*d)+2*(d*d)+d+2*(d*d)+5*slots+slots*((1+2*m)*d)+
      2*(d*d)+2*(m*d)+2*(m*half d) = _
    ring
  rw [work]
  change _ ≤ child + ((1024+64*2^(half d))*(m+d+2)^2 + 64*(m+d+2)^3*(W+2))
  calc
    _ ≤ child+96+4*(m*d)+6*(d*d)+d+(3*(6*W*d+2)+1)*(5+(1+2*m)*d)+
        2*(m*d)+672+100*(m+d+2)^2+64*2^(half d)*(m+d+2)^2 := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem short_window_room {m d} (B : Mat m d) (child : ℕ) (high : 257<child)
    (ad : SlideOracleV2.Admissible B) (w : Window) (fit : (shortBudget child B).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs B) child high
    l.work+672+100*(m+d+2)^2 ≤ w.hi ∧ m<w.hi ∧ d<w.hi ∧
      SlideInner.bitsOfVolume B (half d)+1 < w.hi ∧ shortWords m d (width B) ≤ (w.env 0).width := by
  intro l
  have ends : l.work+672+100*(m+d+2)^2+_ ≤ w.hi := (short_layout_room B child high ad).trans fit.1
  have mh := ad.columns_le_rows
  have work : l.work+96 < w.hi := by omega
  have start := l.outputStart
  have last : l.dst ≤ l.work := by short_layout l
  have rows := Nat.le_mul_of_pos_right m ad.positive
  have allocated : l.data=l.desc+5*(3*(SlideInner.bitsOfVolume B (half d)+1)+1) := by
    change SlidePort.dataBase child (Mapped.shortArgs B) .shortVia = _
    rw [SlidePort.dataBase,((ConditionProgram.half_slots B).1)]; rfl
  have dataEnd : l.data ≤ l.work := by short_layout l
  have wide : shortWords m d (width B)+_+2 ≤ (w.env 0).width := fit.2
  exact ⟨(by omega),by omega,by omega,by omega,by omega⟩

/-- Covers any actual inner query, including its dense basic arena. -/
theorem short_basic_room {m d r} (D : Mat m d) (child : ℕ) (high : 257 < child)
    (ad : SlideOracleV2.Admissible D) (hr : r ≤ half d) (past : List Query) (dual : Bool) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    ∀ room : SlideArena.OneRoom l past r,
      let p := ShortPage.queryBase l past r dual room
      p + 64*2^r*(m+r+2)^2 ≤ (shortBudget child D).top := by
  intro l room p
  have k : half d ≤ d := by unfold half; omega
  have rd := hr.trans k
  have offset := ShortPage.queryBase_le (N := m+d) l past r dual room
    (by omega) (by omega) (by omega)
  exact (Nat.add_le_add offset (by gcongr)).trans (short_layout_room D child high ad)

theorem short_query_shape {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    q.rows = m ∧ q.rank ≤ half d ∧ SlideOracleV2.Admissible q.basis := by
  obtain ⟨lo,hi,_⟩ := SlideOracleV2.half_range large
  obtain ⟨_,_,profile⟩ := shortVia_profile
  have pr := profile (@basicMV) D (half d) ad.independent lo hi (basic_exact _)
  exact ⟨((SlideHistory.shortBound (@basicMV) D (half d)).shape q hit).1,
    (pr.children q hit).2.1,SlideOracleV2.profile_calls pr q hit⟩

theorem shortScaleBounds {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D) :
    8 ≤ m+d+2 ∧ m+d+2 ≤ width D+2 := ⟨by have := ad.columns_le_rows; omega,by unfold C5.width; omega⟩

theorem shortQueryDimensions {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (q : Query) (hit : q ∈ (shortVia (@basicMV) D (half d)).calls) :
    let x := m+d+2
    q.rows ≤ x ∧ q.rank ≤ x ∧ q.rank ≤ d ∧ q.rows+q.rank+2 ≤ x ∧ SlideOracleV2.Admissible q.basis := by
  obtain ⟨rows,rank,dom⟩ := short_query_shape D large ad q hit
  have rd := rank.trans (SlideOracleV2.half_range large).2.2
  exact ⟨by omega,by omega,rd,by omega,dom⟩

theorem shortRecordDimensions {m d i j} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (H : Mat i j) (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls) :
    let x := m+d+2
    i ≤ x ∧ j ≤ x ∧ j ≤ d ∧ i+j+2 ≤ x ∧ SlideOracleV2.Admissible H :=
  shortQueryDimensions D large ad _ hit

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
