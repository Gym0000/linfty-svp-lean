import LinftySVP.Layered.Impl.ReduceBasis.ShortPageNested
import LinftySVP.Layered.Impl.ReduceBasis.TopKernels

/-! Relative oracle reservations and their original caller windows. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
open Algorithm Structured Model Kit ArrayKernel C5
open ArrayAudit (facts)

/-- The rest of the caller page also accommodates the nested frame offset. -/
def cellCap (a : Input) : ℕ := 3^a.n * (a.n+a.S+2)^1900

/-- Physical reservation at the actual child cursor. Address bits use the
same endpoint as the area and budget height. -/
structure RelativeCall₂ {m d} {o : Oracle} (s : SlideOracleV2.Interface o)
    (p : ℕ) (B : Mat m d) (cells words : ℕ) : Prop where
  area : (s.area p B).hi ≤ p + cells
  top : (s.budget p B).top ≤ p + cells
  width : (s.budget p B).width ≤ words + addressBits (p + cells) + 2

theorem RelativeCall₂.mono {m d o s p B cells words C W}
    (h : @RelativeCall₂ m d o s p B cells words) (hc : cells ≤ C) (hw : words ≤ W) :
    RelativeCall₂ s p B C W := by
  have room := Nat.add_le_add_left hc p
  exact ⟨h.area.trans room, h.top.trans room, h.width.trans
    (Nat.add_le_add_right (Nat.add_le_add hw (Nat.size_le_size room)) 2)⟩

/-- An implementer may expose smaller allowances. Only selected queries
of reachable reduction requests have to satisfy the physical inequalities. -/
structure RelativeProvider₂ (s : SlideOracleV2.Interface (@exactMV))
    (cells : Input → ℕ := cellCap) (words : Input → ℕ := stdWidth) : Prop where
  limits : ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    cells a ≤ cellCap a ∧ words a ≤ stdWidth a
  call : ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ (j : Fin a.n) (q : Query),
      q ∈ (selectCoeff (Top.projectedBlock (rounds A j.val).out j)).calls →
      ∀ p : ℕ, 257 < p → RelativeCall₂ s p q.basis (cells a) (words a)

/-- Matrix-local estimates only have to cover admissible inputs. -/
theorem relativeProvider₂_of_size_bounds {s : SlideOracleV2.Interface (@exactMV)}
    (cells words : ℕ → ℕ → ℕ → ℕ)
    (physical : ∀ {m d} (p : ℕ) (B : Mat m d), SlideOracleV2.Admissible B → 257 < p →
      RelativeCall₂ s p B (cells m d (width B)) (words m d (width B)))
    (sizes : ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
      ∀ (j : Fin a.n) (q : Query),
        q ∈ (selectCoeff (Top.projectedBlock (rounds A j.val).out j)).calls →
        cells q.rows q.rank (width q.basis) ≤ cellCap a ∧
        words q.rows q.rank (width q.basis) ≤ stdWidth a) :
    RelativeProvider₂ s := by
  refine ⟨fun _ _ _ => ⟨le_rfl,le_rfl⟩, ?_⟩
  intro a A reach j q occurs p high
  have ad := SlideOracleV2.select_calls _ (SlideOracleV2.round_suffix A reach.1.1 j) q occurs
  obtain ⟨hc,hw⟩ := sizes a A reach j q occurs
  exact (physical p q.basis ad high).mono hc hw

/-- This covers both the final cursor (degree 1900) and the nested primal
and dual cursors (degree 1901). The width bound also holds at binary carries. -/
theorem offset_room₂ (a : Input) {fp p cells : ℕ}
    (offset : p ≤ fp + (a.n+a.S+2)^1901) (storage : cells ≤ cellCap a) :
    p + cells ≤ fp + page a.n a.S :=
  ShortPage.nested_room_degree a.n a.S fp p cells 1901 (by decide) offset
    (storage.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 1900 ≤ 1901))))

theorem RelativeCall₂.inPage {m d o s p B cells words}
    (h : @RelativeCall₂ m d o s p B cells words) {a : Input} {fp : ℕ}
    (offset : p ≤ fp + (a.n+a.S+2)^1901) (storage : cells ≤ cellCap a)
    (word : words ≤ stdWidth a) : ShortPage.ChildFits s a fp p B :=
  ShortPage.childFits_of_size h.area h.top h.width (offset_room₂ a offset storage) word

/-- Queries inside the slide body use the candidate layout associated with
the actual log prefix, including repeated equal records at different positions. -/
def NestedCallsFit₂ (s : SlideOracleV2.Interface (@exactMV)) (a : Input) {d : ℕ}
    (B : Mat a.n d) (k fp : ℕ) (high : 257 < fp) : Prop :=
  let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
  ∀ (past : List Query) {r : ℕ} (Q : Mat a.n r) (dual : Bool)
    (visit : SlideArena.Prefix (past ++ [SlideHistory.record (@exactMV) Q]) (slide (@exactMV) B k).calls),
    ShortPage.ChildFits s a fp (ShortPage.queryBase l past r dual (SlideArena.room l past visit)) Q

/-- The final projection uses the outer layout's work pointer. -/
structure ShortCallsFit₂ (s : SlideOracleV2.Interface (@exactMV)) (a : Input) {d : ℕ}
    (B : Mat a.n d) (k fp : ℕ) (high : 257 < fp) : Prop where
  nested : NestedCallsFit₂ s a B k fp high
  finalCall :
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    ShortPage.ChildFits s a fp l.work (SlideShort.projected (@exactMV) B k)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
