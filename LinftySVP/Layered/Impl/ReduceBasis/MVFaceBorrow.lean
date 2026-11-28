import LinftySVP.Layered.Impl.ReduceBasis.MVFaceEntry
import LinftySVP.Layered.Impl.ReduceBasis.MVStraight
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def Borrow (base d n : ℕ) (m : Memory) := m winner.val=0 ∨ ∃ i : Fin n, m winner.val=((base+i.val*d : ℕ) : ℤ)

theorem Borrow.keep {p d n a b D} (h : Borrow p d n a) (f : SameOutside D a b) (live : winner.val∉D) : Borrow p d n b := by
  unfold Borrow at *; rw [f _ live]; exact h

private theorem choose_pointer (a : Memory) (lit : a 44=0) :
    ∃ b, Physical chooseCode a b ∧ SameOutside chooseWrites a b ∧ (b 134=a 134 ∨ b 134=a 138) := by
  let os : Ops := [.mul addr ratio (metric+1),.mul aux metric (ratio+1),.sub flag aux addr]
  let b := evalBlock os a
  obtain ⟨p, f⟩ := Physical.blockFrame os a {47,48,49}
  by_cases h : 0 < b flag.val
  · let cp := qmov ratio metric ++ [mov winner 138]
    obtain ⟨yes, g⟩ := Physical.blockFrame cp b chooseWrites
    have zero : b 44=0 := (f 44 (by decide)).trans lit
    refine ⟨_,p.seq (Physical.yes h yes),(f.mono (by decide)).trans g,Or.inr ?_⟩
    simpa [cp,qmov,mov,winner,ratio,metric,MV.zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero] using f 138 (by decide)
  · have no := Physical.no (r := flag) (a := block (qmov ratio metric ++ [mov winner 138])) h (Physical.skip b)
    have keep := (f.mono (show ({47,48,49} : Finset ℕ)⊆chooseWrites by decide)).update (by decide : ctl∈chooseWrites) 1
    exact ⟨_,p.seq no,keep,Or.inl (by simpa [Finsupp.update_apply,show ctl=256 from rfl] using f 134 (by decide))⟩

theorem borrow_visit {m d B t V p s tp vp a} (h : @Input m d B t V p s tp vp a) (i : Fin V.length)
    (ix : a 136=(i.val : ℤ)) (prior : Borrow vp d V.length a) :
    ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ Borrow vp d V.length b := by
  obtain ⟨g,run,ag,addr,_,_⟩ := visitPrefix h i ix
  obtain ⟨u,choose,gu,which⟩ := choose_pointer g ((ag 44 (by decide)).trans h.literals.1)
  refine ⟨u,Physical.append (ys := [chooseCode]) run (choose.seq (Physical.skip _)),
    (ag.mono (by decide)).trans (gu.mono (by decide)),?_⟩
  rcases which with same | selected
  · unfold Borrow; rwa [show u winner.val=a winner.val from same.trans (ag _ (by decide))]
  · exact Or.inr ⟨i,selected.trans addr⟩

theorem body_borrow {m d B t V p s tp vp a} (h : @Input m d B t V p s tp vp a) :
    ∃ b, Physical body a b ∧ Borrow vp d V.length b := by
  let os := qset ratio 0 ++ [.const winner 0]
  let v := evalBlock os a
  have st := Physical.blockRun os a (by simp [os,qset,Named.Op.lower])
  have fr : SameOutside writes a v := evalBlock_frame (by simp [os,qset,ratio,winner,writesIn,Named.Op.lower,bank,Op.writeAddress,writes,locals])
  have no : v winner.val=0 := by simp [v,os,qset,ratio,winner,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have hv := h.keep fr
  obtain ⟨b,run,_,borrow⟩ := framedTimes 136 137 count visit V.length writes visitWrites
    (fun _ => Borrow vp d V.length) fr (Or.inl no) hv.listLen hv.literals.1 hv.literals.2.1
    (fun _ _ _ f old => old.keep f (by decide))
    (fun i _ prior old ix => borrow_visit (h.keep prior) i ix old)
  exact ⟨b,st.seq (run.seq (Physical.skip _)),borrow⟩

theorem Borrow.safe {vp n d ptr dp : ℕ} {m : Memory} (h : Borrow vp d n m) (p : m winner.val=(ptr : ℤ))
    (room : vp+n*d≤dp) : ReadableDuring ptr dp d := by
  rcases h with null|⟨i,addr⟩
  · have eq : ptr=0 := by omega
    intro _ ne; exact False.elim (ne eq)
  · have eq : ptr=vp+i.val*d := by exact_mod_cast p.symm.trans addr
    have lim := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at lim
    apply ReadableDuring.left; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
