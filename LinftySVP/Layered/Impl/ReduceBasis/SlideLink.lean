import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost

/-! Relink an already verified prefix at the original right-associated call
site. The two texts have identical placed instruction lists and return PCs. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLink
open Algorithm Structured Kit ArrayKernel MV SlideSteps

def before (xs : List Text) (t : Text) := xs.foldr .seq t
theorem size (xs : List Text) (t : Text) :
    (lowered (before xs t)).size=(lowered (seqs xs)).size+(lowered t).size := by
  induction xs with
  | nil => simp [before,seqs,Named.Stmt.lower,Stmt.size]
  | cons a xs ih =>
    change (lowered a).size+(lowered (before xs t)).size=((lowered a).size+(lowered (seqs xs)).size)+(lowered t).size
    rw [ih,Nat.add_assoc]

theorem instructions (xs : List Text) (t : Text) (pc : ℕ) :
    fragment ctl (lowered (before xs t)) pc=fragment ctl (lowered (seqs xs)) pc++
      fragment ctl (lowered t) (pc+(lowered (seqs xs)).size) := by
  induction xs generalizing pc with
  | nil =>
    change fragment ctl (lowered t) pc=[]++fragment ctl (lowered t) (pc+0)
    simp
  | cons a xs ih =>
    change fragment ctl (.seq (lowered a) (lowered (before xs t))) pc =
      fragment ctl (.seq (lowered a) (lowered (seqs xs))) pc++
        fragment ctl (lowered t) (pc+((lowered a).size+(lowered (seqs xs)).size))
    rw [fragment_seq,fragment_seq,ih,List.append_assoc,Nat.add_assoc]

theorem steps {w m v n} (xs : List Text) (t : Text) (run : Steps w (.seq (seqs xs) t) m v n) :
    Steps w (before xs t) m v n := by
  intro u hu
  obtain ⟨out,mem,pc,live,atPC⟩ := run u hu
  refine ⟨out,mem,?_,live,?_⟩
  · rw [size]; exact pc
  · intro prog h place lim stop
    refine atPC prog h ?_ lim ?_
    · change Structured.At prog u.pc (fragment ctl (.seq (lowered (seqs xs)) (lowered t)) u.pc)
      rw [fragment_seq,← instructions]; exact place
    · rw [size] at stop; exact stop

theorem paid {D P Q S a b} (xs : List Text) (t : Text)
    (p : Paid (seqs xs) D P Q a) (q : Paid t D Q S b) : Paid (before xs t) D P S (a+b) := by
  obtain ⟨bound,run⟩ := p.seq q
  refine ⟨bound,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,bd,fr,out⟩ := run w fit u h
  exact ⟨v,k,steps xs t st,bd,fr,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLink
