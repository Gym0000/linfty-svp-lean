import LinftySVP.Layered.Impl.ReduceBasis.MVPopFold
import LinftySVP.Layered.Impl.ReduceBasis.MVStraight

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

/-- The selected payload begins immediately after the state word of the
returned parity index, including in the presence of duplicate vectors. -/
def Located (base d n : ℕ) (a : Memory) := a winner.val=0 ∨
  ∃ j : Fin n, a index.val=(j.val : ℤ) ∧ a winner.val=((Slots.atIndex base d j.val+1 : ℕ) : ℤ)

theorem Located.keep {base d n a b D} (h : Located base d n a) (f : SameOutside D a b)
    (w : winner.val∉D) (ix : index.val∉D) : Located base d n b := by
  unfold Located at h ⊢; rw [f _ w,f _ ix]; exact h

private theorem take_loc {base d n} (i : Fin n) (a : Memory) (ix : a 148=(i.val : ℤ))
    (ptr : a 151=((Slots.atIndex base d i.val+1 : ℕ) : ℤ)) (lit : a 44=0) :
    ∃ b, Physical take a b ∧ SameOutside selectWrites a b ∧ Located base d n b := by
  let os := qmov score metric ++ [mov winner 151,mov index 148]
  obtain ⟨run, fr⟩ := Physical.blockFrame os a selectWrites
  exact ⟨_,run,fr,Or.inr ⟨i,by simp [os,score,index,winner,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit,ix],
    by simp [os,score,index,winner,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit,ptr]⟩⟩

private theorem select_loc {base d n} (i : Fin n) (a : Memory) (ix : a 148=(i.val : ℤ))
    (ptr : a 151=((Slots.atIndex base d i.val+1 : ℕ) : ℤ)) (lit : a 44=0) (h : Located base d n a) :
    ∃ b, Physical selectCode a b ∧ SameOutside selectWrites a b ∧ Located base d n b := by
  by_cases live : 0 < a winner.val
  · let os : Ops := [.mul addr metric (score+1),.mul aux score (metric+1),.sub flag aux addr]
    let b := evalBlock os a
    obtain ⟨cmp, ab⟩ := Physical.blockFrame os a {47,48,49}
    by_cases c : 0 < b flag.val
    · obtain ⟨v,run,f,l⟩ := take_loc i b ((ab _ (by decide)).trans ix) ((ab _ (by decide)).trans ptr)
        ((ab _ (by decide)).trans lit)
      exact ⟨v,Physical.yes live (cmp.seq (Physical.yes c run)),(ab.mono (by decide)).trans f,l⟩
    · have fr := (ab.mono (show ({47,48,49} : Finset ℕ)⊆({47,48,49,ctl} : Finset ℕ) by decide)).update (by decide : ctl∈({47,48,49,ctl} : Finset ℕ)) 1
      exact ⟨_,Physical.yes live (cmp.seq (Physical.no c (Physical.skip b))),fr.mono (by decide),h.keep fr (by decide) (by decide)⟩
  · obtain ⟨b,run,fr,old⟩ := take_loc i a ix ptr lit
    let reset := (SameOutside.refl ({ctl} : Finset ℕ) b).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    exact ⟨_,Physical.no live run,fr.update (by decide) 1,old.keep reset (by decide) (by decide)⟩

theorem pending_loc {m d B t p s tp a base n} (src : @Prices m d B t p s tp a) (i : Fin n) (z : Coeff d)
    (srcZ : CoeffAt a (Slots.atIndex base d i.val+1) z) (it : a 148=(i.val : ℤ))
    (slot : a 150=(Slots.atIndex base d i.val : ℤ)) (h : Located base d n a) :
    ∃ b, Physical pending a b ∧ SameOutside visitWrites a b ∧ Located base d n b := by
  obtain ⟨g,run,ag,ptr,_,_⟩ := pendingPrefix src z _ slot srcZ
  obtain ⟨u,choose,gu,loc⟩ := select_loc i g ((ag _ (by decide)).trans it) ptr
    ((ag _ (by decide)).trans src.literals.1) (h.keep ag (by decide) (by decide))
  exact ⟨u,Physical.append (ys := [selectCode]) run (choose.seq (Physical.skip _)),
    (ag.mono (by decide)).trans (gu.mono (by decide)),loc⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
