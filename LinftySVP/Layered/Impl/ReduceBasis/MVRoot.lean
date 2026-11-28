import LinftySVP.Layered.Impl.ReduceBasis.MVHeight
import LinftySVP.Layered.Impl.ReduceBasis.MVWordPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel

def rootRegs : Finset ℕ := {47,53,54,55,56,57,ctl}
def midpoint : Ops := [.add 56 53 54,.ediv 56 56 two,.mul 57 56 56]
def narrow : Text := ifLE 57 114 (op (mov 53 56)) (op (mov 54 56))
def gap : Ops := [.sub 55 54 53,dec 55]
def rootStep := seqs [block midpoint,narrow,block gap]

private theorem narrow_path (x l r : ℕ) (m : Memory) (xl : m 114=(x : ℤ))
    (lv : m 53=(l : ℤ)) (rv : m 54=(r : ℤ)) (h : l+1<r) (floor : l ≤ x.sqrt ∧ x.sqrt<r) (lit : Literals m) :
    ∃ (a : Memory) (l' r' : ℕ), Physical rootStep m a ∧ SameOutside rootRegs m a ∧ a 53=(l' : ℤ) ∧ a 54=(r' : ℤ) ∧
      a 55=((r'-l'-1 : ℕ) : ℤ) ∧ l'<r' ∧ l' ≤ x.sqrt ∧ x.sqrt<r' ∧ r'-l'<r-l := by
  let mid := (l+r)/2
  have lm : l < mid := by dsimp [mid]; omega
  have mr : mid<r := by dsimp [mid]; omega
  let b := evalBlock midpoint m
  obtain ⟨st, mb⟩ := Physical.blockFrame midpoint m {56,57}
  have val : b 56=(mid : ℤ) := by simp [b,midpoint,mid,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lv,rv,lit.2.2]
  have square : b 57=((mid*mid : ℕ) : ℤ) := by
    simp [b,midpoint,mid,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lv,rv,lit.2.2]
  let test : I := .sub flag 57 114
  let c := (test.lower bank 0).eval b false
  have t := Physical.instruction test b (by simp [test,Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  have mc : SameOutside {47,56,57} m c := (mb.mono (by decide)).trans (bc.mono (by decide))
  have bx : b 114=(x : ℤ) := (mb 114 (by decide)).trans xl
  have condition : c flag.val=((mid*mid : ℕ) : ℤ)-x := by simp [c,test,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,square,bx]
  have cm := (bc 56 (by decide)).trans val
  have cz := (mc 44 (by decide)).trans lit.1
  have branch : ∃ (e : Memory) (l' r' : ℕ), Physical narrow b e ∧ SameOutside rootRegs m e ∧ e 53=(l' : ℤ) ∧ e 54=(r' : ℤ) ∧
      l'<r' ∧ l' ≤ x.sqrt ∧ x.sqrt<r' ∧ r'-l'<r-l := by
    by_cases take : mid*mid≤x
    · let op' := mov 53 56
      let e := ((op'.lower bank 0).eval c false).update ctl 1
      have off : ¬0 < c flag.val := by rw [condition]; omega
      have run := Physical.instruction op' c (by simp [op',mov,Named.Op.lower])
      have fr : SameOutside rootRegs m e := ((mc.mono (by decide)).update (by decide : 53∈rootRegs) _).update (by decide) 1
      refine ⟨e,mid,r,t.seq (Physical.no (r := flag) off run),fr,?_,?_,mr,Nat.le_sqrt.mpr take,floor.2,by omega⟩
      · simp [e,op',mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,cm,cz]
      · simp [e,op',mov,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,(mc 54 (by decide)).trans rv]
    · let op' := mov 54 56
      let e := (op'.lower bank 0).eval c false
      have on : 0 < c flag.val := by rw [condition]; omega
      have run := Physical.instruction op' c (by simp [op',mov,Named.Op.lower])
      have fr : SameOutside rootRegs m e := (mc.mono (by decide)).update (by decide : 54∈rootRegs) _
      refine ⟨e,l,mid,t.seq (Physical.yes (r := flag) on run),fr,?_,?_,lm,floor.1,Nat.sqrt_lt.mpr (by omega),by omega⟩
      · simp [e,op',mov,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,(mc 53 (by decide)).trans lv]
      · simp [e,op',mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cm,cz]
  obtain ⟨e,a,b,choice,fr,lp,rp,lt,ls,sh,dec'⟩ := branch
  obtain ⟨last, ef⟩ := Physical.blockFrame gap e {55}
  have oneE := (fr 45 (by decide)).trans lit.2.1
  refine ⟨_,a,b,st.seq (choice.seq (last.seq (Physical.skip _))),fr.trans (ef.mono (by decide)),(ef _ (by decide)).trans lp,
    (ef _ (by decide)).trans rp,?_,lt,ls,sh,dec'⟩
  simp [gap,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lp,rp,oneE]; omega

theorem sqrt_path (x : ℕ) (m : Memory) (src : m 114=(x : ℤ)) (lit : Literals m) :
    ∃ u, Physical (isqrt 114 fuel) m u ∧ SameOutside (insert fuel.val rootRegs) m u ∧ u fuel.val=(x.sqrt : ℤ) := by
  let rec body (r l : ℕ) (a : Memory) (right : a 54=(r : ℤ)) (left : a 53=(l : ℤ)) (count : a 55=((r-l-1 : ℕ) : ℤ))
      (lt : l<r) (floor : l ≤ x.sqrt ∧ x.sqrt<r) (word : a 114=(x : ℤ)) (la : Literals a) :
      ∃ b, Physical (.whilePos 55 rootStep) a b ∧ SameOutside rootRegs a b ∧ b 53=(x.sqrt : ℤ) := by
    by_cases small : l+1<r
    · obtain ⟨b,l',r',run,ab,lp,rp,gap,lt',ls,sh,dec⟩ := narrow_path x l r a word left right small floor la
      let e := b.update ctl 1
      have reset := (SameOutside.refl ({ctl} : Finset ℕ) b).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
      have ae := ab.update (by decide : ctl∈rootRegs) 1
      obtain ⟨v,tail,fr,res⟩ := body r' l' e ((reset _ (by decide)).trans rp) ((reset _ (by decide)).trans lp)
        ((reset _ (by decide)).trans gap) lt' ⟨ls,sh⟩ ((ae _ (by decide)).trans word) (local_literals (ae.mono (by decide : rootRegs⊆locals 58)) la)
      exact ⟨v,Physical.more (r := 55) (by change 0 < a 55; rw [count]; omega) run tail,ae.trans fr,res⟩
    · have eq : l=x.sqrt := by omega
      exact ⟨_,Physical.stop (r := 55) (by change ¬0 < a 55; rw [count]; omega),(SameOutside.refl _ _).update (by decide) 1,
        by simp [Finsupp.update_apply,show ctl=256 from rfl,left,eq]⟩
  termination_by r-l
  let os : Ops := [.const 53 0,.add 54 114 one,mov 55 114]
  let a := evalBlock os m
  obtain ⟨start, fr⟩ := Physical.blockFrame os m rootRegs
  have vals : a 54=((x+1 : ℕ) : ℤ) ∧ a 53=0 ∧ a 55=(x : ℤ) := by
    simp [a,os,mov,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,src,lit.1,lit.2.1]
  obtain ⟨b,loop,ab,found⟩ := body (x+1) 0 a vals.1 vals.2.1 (by simpa using vals.2.2) (by omega)
    ⟨Nat.zero_le _,Nat.lt_succ_of_le (Nat.sqrt_le_self x)⟩ ((fr _ (by decide)).trans src) (local_literals (fr.mono (by decide : rootRegs⊆locals 58)) lit)
  have save := Physical.instruction (mov fuel 53) b (by simp [mov,Named.Op.lower])
  have mb := fr.trans ab
  have zz := (mb 44 (by decide)).trans lit.1
  refine ⟨_,start.seq (loop.seq (save.seq (Physical.skip _))),?_,?_⟩
  · simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
      (mb.mono (Finset.subset_insert fuel.val _)).update (Finset.mem_insert_self ..) (b 53+b 44)
  · simp [mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,found,zz]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
