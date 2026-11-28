import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveVisitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideArena
open SlideShort (Layout)

/-- The child high address uses shape and the actual placement. Oracle areas
need no monotonicity in rank or address. -/
theorem sameTop {m d n h h'} (hi : ℕ → ℕ) (a : SlideMove.Layout m d n h)
    (b : SlideMove.Layout m d n h') (eq : a.fp=b.fp) (dual : Bool) : moveTop hi a dual=moveTop hi b dual := by
  cases a; cases b; dsimp only at eq; subst_vars; rfl

noncomputable def height (hi : ℕ → ℕ) (m d n p : ℕ) (dual : Bool) : ℕ := by
  classical
  let candidates := {a : Σ qs, SlideMove.Layout m d n qs // a.2.fp=p}
  exact if h : Nonempty candidates then moveTop hi (Classical.choice h).val.2 dual else 0

theorem height_eq {m d n qs} (hi : ℕ → ℕ) (a : SlideMove.Layout m d n qs)
    (p : ℕ) (hp : a.fp=p) (dual : Bool) : moveTop hi a dual=height hi m d n p dual := by
  classical
  let C := {b : Σ qs, SlideMove.Layout m d n qs // b.2.fp=p}
  have ex : Nonempty C := ⟨⟨⟨qs,a⟩,hp⟩⟩
  unfold height; rw [dite_eq_left ex]
  exact sameTop hi a _ (hp.trans (Classical.choice ex).property.symm) dual

structure Bound {m d k h} (l : Layout m d k h) (hi : ℕ → ℕ) (top : ℕ) : Prop where
  frames : moveFp l+96 ≤ top
  numeric : SlideTour.ceiling (tables l) ≤ top
  move : ∀ (n : ℕ), n≤d → ∀ b : Bool, height hi m d n (if b then sweepFp l else moveFp l) b ≤ top

noncomputable def frameCeiling {m d k h} (l : Layout m d k h) (hi : ℕ → ℕ) :=
  max (moveFp l+96) (max (SlideTour.ceiling (tables l))
    ((Finset.range (d+1)).sup (fun n => max (height hi m d n (sweepFp l) true) (height hi m d n (moveFp l) false))))

theorem bounded {m d k h} (l : Layout m d k h) (hi : ℕ → ℕ) :
    Bound l hi (frameCeiling l hi) := by
  refine ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),?_⟩
  intro n hn b
  have hit : n∈Finset.range (d+1) := by simp; omega
  have cap := Finset.le_sup (f := fun i => max (height hi m d i (sweepFp l) true) (height hi m d i (moveFp l) false)) hit
  have le := cap.trans ((le_max_right ..).trans (le_max_right ..) : _ ≤ frameCeiling l hi)
  cases b
  · exact (le_max_right ..).trans le
  · exact (le_max_left ..).trans le

theorem Bound.mono {m d k h l hi a b} (old : @Bound m d k h l hi a) (le : a≤b) : Bound l hi b :=
  ⟨old.frames.trans le,old.numeric.trans le,fun n hn flag => (old.move n hn flag).trans le⟩

theorem Bound.paysArea {m d k h l hi top} (bound : @Bound m d k h l hi top) (past : List Query) (n : ℕ)
    (hn : n≤d) (dual : Bool) (room : OneRoom l past n) : moveTop hi (moveLayout l past n dual room) dual ≤ top :=
  (height_eq hi (moveLayout l past n dual room) _ rfl dual).le.trans (bound.move n hn dual)

/-- Membership of the current occurrence puts the queried matrix inside the
same finite reservation even when an identical record has appeared before. -/
theorem atMove {m d n i} {o : Oracle} {s : SlideOracleV2.Interface o} {total past : List Query} {hi : ℕ → ℕ}
    (all : ∀ q∈total, Visit s hi q.basis) (B : Mat m d) (U : Change d) (dual : Bool)
    (hit : Prefix (past++(C5.moveAt o B U i n dual).calls) total) :
    Visit s hi (SlideHistory.selected B U i n dual) := by
  rw [SlideHistory.moveAt_calls] at hit
  obtain ⟨later,rfl⟩ := hit
  exact all (SlideHistory.record o (SlideHistory.selected B U i n dual)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
