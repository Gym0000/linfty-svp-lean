import LinftySVP.Layered.Enumeration.Impl.Amplify.JournalFinite
import LinftySVP.Layered.Enumeration.Impl.Amplify.CallMemory

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf Main.Impl.Basic

def JournalEntry (p : Prices) (a : Input) (w : Window)
    (F : HProp) (left : ℕ) (j : Journal a.n) (u : Memory) : Prop :=
  let c := roundChild p a w
  holds (resumed .round w c
    ((packet c (p.handle a) ∗ journalRep p a j) ∗ Image.callFrame w c (payload p a) [(left : ℤ)]) ∗ F) u ∧
    j.rows.length ≤ collectionLimit a left + basicCredit a

theorem afterRound_journal {p : Prices} {a : Input} {w : Window} {F : HProp}
    {left : ℕ} {y : Finset (Vec a.n)} {u : Memory} (h : afterRound p a w F left y u) :
    ∃ j : RealJournal p a, j.val.active = y ∧ JournalEntry p a w F left j.val u := by
  let c := roundChild p a w
  let A := Image.callFrame w c (payload p a) [(left : ℤ)]
  change holds (resumed .round w c ((packet c (p.handle a) ∗
    collection p a (collectionLimit a left+basicCredit a) y) ∗ A) ∗ F) u at h
  obtain ⟨D,ret,fr,⟨view,flag⟩,hF,dis,eq⟩ := h
  obtain ⟨base,part⟩ := view
  obtain ⟨own,frame,⟨pk,log,hp,⟨j,cap,active,rep⟩,disj,merge⟩,hf,gap,keep⟩ := part
  let J := journalRep p a j
  have switched : ((packet c (p.handle a) ∗ J) ∗ A) (Function.update ret 0 (some c.ptr)) :=
    ⟨own,frame,⟨pk,log,hp,rep,disj,merge⟩,hf,gap,keep⟩
  exact ⟨⟨j,log,rep⟩,active,⟨D,ret,fr,⟨⟨base,switched⟩,flag⟩,hF,dis,eq⟩,cap⟩

theorem JournalEntry.returned {p : Prices} {a : Input} {w : Window} {F : HProp}
    {left : ℕ} {j : Journal a.n} {u : Memory} (h : JournalEntry p a w F left j u) :
    Returned p a w (payload p a) [(left : ℤ)] (journalRep p a j) F u :=
  resumed_memory h.1

/-- Take a single uniform fuel over the finite collection of represented
journals. The model is shared by the executions of every request. -/
theorem update_uniform {s : Image} {a : Input} {w : Window} {F : HProp}
    {left : ℕ} {y : Finset (Vec a.n)} {L : ℕ} {t : Stmt} {α : Type} {out : α → Memory → Prop} {model : Comp α}
    (run : ∀ j : RealJournal s.prices a, j.val.active = y →
      USim (s.prices.window a) L t (JournalEntry s.prices a w F left j.val) model out) :
    USim (s.prices.window a) L t (afterRound s.prices a w F left y) model out := by
  classical
  haveI := journal_finite s.prices a
  haveI := Fintype.ofFinite (RealJournal s.prices a)
  -- The finite type is supplied by the physical journal's width and capacity.
  let step (j : RealJournal s.prices a) := if h : j.val.active = y then (run j h).choose else 0
  let B := (Finset.univ : Finset (RealJournal s.prices a)).sup step
  refine ⟨B,fun st hs live => ?_⟩
  obtain ⟨j,hj,rep⟩ := afterRound_journal hs
  obtain ⟨sim,stop⟩ := (run j hj).choose_spec st rep live
  have bd : step j ≤ B := Finset.le_sup (f := step) (Finset.mem_univ j)
  have eq : step j = (run j hj).choose := dif_pos hj
  rw [eq] at bd
  exact ⟨sim,stop.mono bd⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
