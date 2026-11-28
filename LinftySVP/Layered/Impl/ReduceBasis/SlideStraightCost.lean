import LinftySVP.Layered.Impl.ReduceBasis.SlideBudget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideStraightCost
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def price : Text → Option ℕ
  | .skip => some 0
  | .atom (.fairBit _) => none
  | .atom _ => some 1
  | .seq a b => do return (←price a)+(←price b)
  | .ifPos _ a b => do return max (1+(←price a)) (3+(←price b))
  | .whilePos _ _ => none

private def Limited (t : Text) (u v : Memory) (n : ℕ) :=
  ∃ b : Budget, ∀ w, b.fits w → ∃ j, Steps w t u v j ∧ j≤n

private theorem atomRun (o : I) (m : Memory) (det : ∀ r, o.lower bank 0≠.fairBit r) :
    Limited (op o) m ((o.lower bank 0).eval m false) 1 := by
  let b := blockBudget [o] m
  refine ⟨b,fun w fit => ?_⟩
  exact ⟨1,Steps.atom o det (safeOfFit [o] m (by simpa using det) w fit).2.1,le_rfl⟩

private theorem path (t : Text) (m : Memory) {n} (ok : price t=some n) : ∃ v, Limited t m v n := by
  induction t generalizing m n with
  | skip =>
    obtain rfl : n=0 := (Option.some.inj ok).symm
    exact ⟨m,⟨0,0,0⟩,fun w _ => ⟨0,Steps.skip w m,le_rfl⟩⟩
  | atom o =>
    cases o <;> first | contradiction |
      (obtain rfl : n=1 := (Option.some.inj ok).symm
       exact ⟨_,atomRun _ m (by simp [Named.Op.lower])⟩)
  | seq a b ia ib =>
    obtain ⟨i,ha,j,hb,rfl⟩ : ∃ i, price a=some i ∧ ∃ j, price b=some j ∧ i+j=n := by simpa [price,Option.bind_eq_some_iff] using ok
    obtain ⟨m₁,A,ra⟩ := ia m ha
    obtain ⟨v,B,rb⟩ := ib m₁ hb
    refine ⟨v,A.join B,fun w fit => ?_⟩
    obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
    obtain ⟨i,st,hi⟩ := ra w af
    obtain ⟨j,tt,hj⟩ := rb w bf
    exact ⟨_,st.seq tt,Nat.add_le_add hi hj⟩
  | ifPos r a b ia ib =>
    obtain ⟨i,ha,j,hb,rfl⟩ : ∃ i, price a=some i ∧ ∃ j, price b=some j ∧ max (1+i) (3+j)=n := by simpa [price,Option.bind_eq_some_iff] using ok
    by_cases pos : 0 < m r.val
    · obtain ⟨v,A,run⟩ := ia m ha
      refine ⟨v,(Physical.control 1 (m r.val)).join A,fun w fit => ?_⟩
      obtain ⟨⟨cap,wide⟩,rest⟩ := Budget.fits_join.mp fit
      obtain ⟨k,st,bd⟩ := run w rest
      exact ⟨_,Steps.ifTrue pos cap wide st,(Nat.add_le_add_left bd 1).trans (le_max_left ..)⟩
    · obtain ⟨v,A,run⟩ := ib m hb
      refine ⟨v.update ctl 1,(Physical.control 3 (m r.val)).join A,fun w fit => ?_⟩
      obtain ⟨⟨cap,wide⟩,rest⟩ := Budget.fits_join.mp fit
      obtain ⟨k,st,bd⟩ := run w rest
      exact ⟨_,Steps.ifFalse pos cap wide st,(show 1+k+2≤3+j by omega).trans (le_max_right ..)⟩
  | whilePos => contradiction

theorem steps {t : Text} {n} (ok : price t=some n) : ∀ m w v k, Steps w t m v k → k≤n := by
  intro m w v k run
  obtain ⟨u,b,sound⟩ := path t m ok
  obtain ⟨j,same,paid⟩ := sound b.window b.fits_window
  exact (SlideFuel.count_unique run same).le.trans paid

theorem paid {t D P Q n} (f : SlideSteps.Fragment t D P Q) (ok : price t=some n) :
    Paid t D P Q n := by
  apply (SlideBudget.paid_iff f n).mpr
  exact (SlideBudget.actual_le_iff f n).mpr (fun m _ w v k path => steps ok m w v k path)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideStraightCost
