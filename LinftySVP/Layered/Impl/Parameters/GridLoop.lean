import LinftySVP.Layered.Impl.Parameters.GridStep
import LinftySVP.Layered.Impl.Prime.Input

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Grid
open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open Implementation.ClosureScaleGridMath

def fuel (a : Input) := 7+count a*(stepFuel a+3)

private theorem loop {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) (t j p : ℕ)
    (endIndex : j+t = count a) (lo : 257 < p) (hi : p+2*t ≤ w.hi) (jp : j ≤ p)
    {m : Memory} (c : Cursor a j p m) (flag : m 210 = guardValue (scaleAt a.B j) (scaleUpper a.B a.valid.1))
    (word : bits (m 210) ≤ (w.env 0).width) :
    ∃ u k, Steps w (.whilePos 210 body) m u k ∧ k ≤ 3+t*(stepFuel a+3) ∧
      SameOutside (changes p t) m u ∧ Cursor a (count a) (p+2*t) u ∧
      ∀ i, i < t → Rational.Pair u (p+2*i) (scaleAt a.B (j+i)) := by
  induction t generalizing j p m with
  | zero =>
    simp only [Nat.add_zero] at endIndex
    have off : ¬0 < m 210 := by
      rw [flag,guard_pos,endIndex]
      exact not_le.mpr (firstAbove_above a.B a.valid.1 a.valid.2)
    have room : 256 < w.hi := by omega
    let v := m.update ctl 1
    have f : SameOutside ({ctl} : Finset ℕ) m v := (SameOutside.refl _ _).update (by simp) 1
    have cv := cursor_keep c f (by intro i l h; simp [show ctl = 256 from rfl]; omega)
    refine ⟨_,_,Steps.whileDone off room word,by simp,f.mono (Finset.singleton_subset_iff.mpr
      (Finset.mem_union_left _ (by decide))),by simpa only [Nat.mul_zero,Nat.add_zero,endIndex] using cv,by omega⟩
  | succ t ih =>
    have jlt : j < count a := by omega
    have on : 0 < m 210 := by rw [flag,guard_pos]; exact (lt_firstAbove_iff ..).mp jlt
    obtain ⟨v,l,first,lb,ff,cv,gv,wv,pn,pd⟩ := step c lo (by omega) jlt jp fit
    let s := v.update ctl 1
    have reset : SameOutside ({ctl} : Finset ℕ) v s := (SameOutside.refl _ _).update (by simp) 1
    have cv' := cursor_keep cv reset (by intro i l h; simp [show ctl = 256 from rfl]; omega)
    have g : s 210 = v 210 := reset _ (by decide)
    obtain ⟨z,k,rest,kb,rf,cz,out⟩ := ih (j+1) (p+2) (by omega) (by omega) (by omega)
      (by omega) cv' (g.trans gv) (g ▸ wv)
    have carry : SameOutside (changes p 1) m s :=
      ff.trans (reset.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))))
    have small : changes p 1 ⊆ changes p (t+1) := by
      intro i h; simp only [changes,Finset.mem_union,Finset.mem_Ico] at h ⊢
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have suffix : changes (p+2) t ⊆ changes p (t+1) := by
      intro i h; simp only [changes,Finset.mem_union,Finset.mem_Ico] at *; rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (by omega)
    refine ⟨z,_,Steps.whileMore (r := (210 : Fin 256)) on (by change 256 < _; omega) word first rest,
      ?_,(carry.mono small).trans (rf.mono suffix),by rwa [show p+2*(t+1) = p+2+2*t by omega],?_⟩
    · rw [Nat.succ_mul]; omega
    · intro i ii
      cases i with
      | zero =>
        have keep (x : ℕ) (b : p ≤ x) (h : x ≤ p+1) : z x = v x := by
          apply (rf x ?_).trans (reset x (by simp [show ctl = 256 from rfl]; omega))
          have bank : x ∉ bankWrites := fun h => by
            have := Finset.mem_range.mp ((by decide : bankWrites ⊆ Finset.range 258) h); omega
          simp [changes,bank]; omega
        simp only [Nat.mul_zero,Nat.add_zero]
        exact ⟨(keep p le_rfl (by omega)).trans pn,(keep (p+1) (by omega) le_rfl).trans pd⟩
      | succ i =>
        simpa only [show p+2*(i+1) = p+2+2*i by omega,show j+(i+1) = j+1+i by omega] using
          out i (by omega)

private theorem readPairs {m : Memory} (ls : List ℚ) (p : ℕ)
    (atPair : ∀ i (hi : i < ls.length), Rational.Pair m (p+2*i) ls[i]) :
    readWordsAt m p (ls.flatMap wordsQ) := by
  induction ls generalizing p with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    have head := atPair 0 (by simp)
    have tail := ih (p+2) (fun i hi => by
      have h := atPair (i+1) (by simpa using hi)
      change Rational.Pair m (p+2*(i+1)) xs[i] at h
      rwa [show p+2*(i+1) = p+2+2*i by omega] at h)
    intro i hi
    cases i with
    | zero => exact head.num
    | succ i =>
      cases i with
      | zero => exact head.den
      | succ i =>
        have left : i < (xs.flatMap wordsQ).length := by
          change i+1+1 < (_ :: _ :: xs.flatMap wordsQ).length at hi
          simpa using hi
        change m (p+(i+1+1)) = (xs.flatMap wordsQ)[i]
        rw [show p+(i+1+1) = p+2+i by omega]
        exact tail i left

theorem path (a : Input) {w : Window} {m : Memory} {p : ℕ} (fit : stdWidth a ≤ w.width)
    (c : Cursor a 0 p m) (lo : 257 < p) (hi : p+2*count a ≤ w.hi) :
    ∃ u k, Steps w code m u k ∧ k ≤ fuel a ∧ SameOutside (changes p (count a)) m u ∧
      Cursor a (count a) (p+2*count a) u ∧
      readWordsAt u p ((scaleGrid a.B a.valid.1).flatMap wordsQ) := by
  obtain ⟨cmp,cf,flag,word⟩ := compare_path c (Nat.zero_le _) fit (by omega)
  obtain ⟨u,k,run,bound,frame,done,each⟩ := loop fit (count a) 0 p (by omega)
    lo hi (Nat.zero_le _) (cursor_keep c cf (by intro i l h; simp; omega)) flag word
  refine ⟨_,_,cmp.seq run,by unfold fuel; omega,(cf.mono ((by decide : ({210,211} : Finset ℕ) ⊆ bankWrites).trans
    Finset.subset_union_left)).trans frame,done,readPairs _ _ ?_⟩
  rw [list_eq a]
  intro i hv
  simp only [List.length_map,List.length_range] at hv
  simp only [List.getElem_map,List.getElem_range]
  simpa using each i hv

end LinftySVP.Layered.Main.Impl.Parameters.Grid
