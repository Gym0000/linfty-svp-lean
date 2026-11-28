import LinftySVP.Layered.Impl.ReduceBasis.PlacementsV2

/-! Place both kinds of shortVia oracle calls at their physical cursors. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
open Algorithm Structured Model Kit ArrayKernel C5

private theorem short_log {m d} (B : Mat m d) (k : ℕ) :
    (shortVia (@exactMV) B k).calls = (slide (@exactMV) B k).calls ++
      [SlideHistory.record (@exactMV) (SlideShort.projected (@exactMV) B k)] := by
  rw [SlideShort.model]

private theorem nested_record_mem {m d r} {B : Mat m d} {k} {past : List Query} {Q : Mat m r}
    (visit : SlideArena.Prefix (past ++ [SlideHistory.record (@exactMV) Q]) (slide (@exactMV) B k).calls) :
    SlideHistory.record (@exactMV) Q ∈ (shortVia (@exactMV) B k).calls := by
  rw [short_log]
  apply List.mem_append_left
  obtain ⟨rest,history⟩ := visit
  rw [←history]
  simp

theorem final_room₂ {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp)
    {cells : ℕ} (storage : cells ≤ cellCap a) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B (blockLength (a.n-j.val))) fp high
    l.work + cells ≤ fp + page a.n a.S := by
  intro B l
  have pos : l.work+96 ≤ fp+(a.n+a.S+2)^1900 := ShortPage.outer_offset reach j large fp high
  exact ShortPage.nested_room a.n a.S fp l.work cells (by omega) storage

theorem nested_room₂ {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257 < fp)
    {cells : ℕ} (storage : cells ≤ cellCap a) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    ∀ (past : List Query) {r : ℕ} (Q : Mat a.n r) (dual : Bool)
      (visit : SlideArena.Prefix (past ++ [SlideHistory.record (@exactMV) Q]) (slide (@exactMV) B k).calls),
      ShortPage.queryBase l past r dual (SlideArena.room l past visit) + cells ≤ fp + page a.n a.S := by
  intro B k l past r Q dual visit
  have rank := ((SlideHistory.shortBound (@exactMV) B k).shape _ (nested_record_mem visit)).2
  have hr : r ≤ a.n := rank.trans
    (max_le (Nat.sub_le ..) ((block_range large).2.2.trans (Nat.sub_le ..)))
  exact offset_room₂ a (ShortPage.query_offset reach j large fp high past r dual hr _) storage

/-- On each selected occurrence both the provider's area and its exact
budget fit the original short frame, including the address contribution to
the operand width. The final record sits after the entire inner history. -/
theorem shortCallsFit₂_of_relative {s : SlideOracleV2.Interface (@exactMV)} {cells words}
    (h : RelativeProvider₂ s cells words) {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    ShortCallsFit₂ s a B (blockLength (a.n-j.val)) fp high := by
  intro B
  let k := blockLength (a.n-j.val)
  let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
  have selected : selectCoeff B = shortVia (@exactMV) B k := ite_eq_right (by omega)
  have call (q : Query) (occurs : q ∈ (shortVia (@exactMV) B k).calls) (p : ℕ) (hp : 257 < p) :
      RelativeCall₂ s p q.basis (cells a) (words a) :=
    h.call a A reach j q (by change q ∈ (selectCoeff B).calls; rwa [selected]) p hp
  obtain ⟨space,word⟩ := h.limits a A reach
  constructor
  · intro past r Q dual visit
    let room := SlideArena.room l past visit
    have rel := call (SlideHistory.record (@exactMV) Q) (nested_record_mem visit) _
      (ShortPage.queryBase_high l past r dual room)
    exact ShortPage.childFits_of_size rel.area rel.top rel.width
      (nested_room₂ reach j large fp high space past Q dual visit) word
  · let H := SlideShort.projected (@exactMV) B k
    have occurs : SlideHistory.record (@exactMV) H ∈ (shortVia (@exactMV) B k).calls := by
      rw [short_log]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have rel := call _ occurs l.work (by short_layout l)
    exact ShortPage.childFits_of_size rel.area rel.top rel.width
      (final_room₂ reach j large fp high space) word

end LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
