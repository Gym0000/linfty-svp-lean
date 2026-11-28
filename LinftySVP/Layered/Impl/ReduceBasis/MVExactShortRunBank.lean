import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRun
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel SlideSteps ConditionBank

/-- Both memories are explicit so that a returning child can pass its bank to
the next fragment without rebuilding either memory from a sparse seed. -/
def Phase (w : Window) (E : Finset ℕ) (t : Text) (P : Memory → Prop) : Prop :=
  ∀ u n, P u → Aligned u n → ∃ v z j, Steps w t u v j ∧ Steps w (code t) n z j ∧
    SameOutside E n z ∧ Aligned v z

theorem Phase.weaken {w E t P P'} (h : Phase w E t P) (f : ∀ u, P' u → P u) : Phase w E t P' :=
  fun u n hu => h u n (f u hu)

theorem Phase.seq {w E t s P Q D} (fst : Phase w E t P) (post : Fragment t D P Q)
    (snd : Phase w E s Q) : Phase w E (.seq t s) P := by
  intro u n hu al
  obtain ⟨x,y,i,raw,renamed,fr,mid⟩ := fst u n hu al
  obtain ⟨b,go⟩ := post
  obtain ⟨x',_,other,_,_,hq⟩ := go b.window b.fits_window u hu
  obtain rfl : x=x' := uniqueMemory raw other
  obtain ⟨v,z,j,last,renamedLast,endFr,eq⟩ := snd x y hq mid
  exact ⟨v,z,i+j,raw.seq last,renamed.seq renamedLast,fr.trans endFr,eq⟩

theorem Phase.skip (w E P) : Phase w E .skip P :=
  fun u n _ al => ⟨u,n,0,Steps.skip w u,Steps.skip w n,SameOutside.refl E n,al⟩

/-- A load checks its effective address even when its destination is in the
bank. A store additionally checks the actual displaced write against E. -/
def touches (E : Finset ℕ) : Ops → Memory → Prop
  | [], _ => True
  | o::os, u => FixedAccess o u ∧ number ((o.lower bank 0).writeAddress u) ∈ E ∧
      touches E os ((o.lower bank 0).eval u false)

private theorem movedWrite (o : I) {u n : Memory} (al : Aligned u n) (fixed : FixedAccess o u) :
    ((o.rename slot).lower bank 0).writeAddress n = number ((o.lower bank 0).writeAddress u) := by
  cases o <;> simp [Named.Op.rename,Named.Op.lower,Op.writeAddress,bank,slot,al _,FixedAccess] at *
  exact fixed.symm

theorem blockRun (w : Window) (E : Finset ℕ) (space : ctl < w.hi) (os : Ops) (u n : Memory)
    (al : Aligned u n) (safe : safeBlock w os u) (ok : touches E os u) :
    ∃ z, Steps w (Layered.block os) u (evalBlock os u) os.length ∧
      Steps w (code (Layered.block os)) n z os.length ∧ SameOutside E n z ∧ Aligned (evalBlock os u) z := by
  induction os generalizing u n with
  | nil => exact ⟨n, Steps.skip w u, Steps.skip w n, SameOutside.refl _ _, al⟩
  | cons o os ih =>
    let n' := ((o.rename slot).lower bank 0).eval n false
    have det : ∀ r, (o.rename slot).lower bank 0 ≠ .fairBit r := by
      have d := safe.1
      cases o <;> simp_all [Named.Op.rename,Named.Op.lower]
    have fs : SameOutside E n n' := by
      intro i outside
      apply Op.eval_preserves
      intro eq
      exact outside (eq ▸ (movedWrite o al ok.1).symm ▸ ok.2.1)
    obtain ⟨z,st,tr,fr,a⟩ := ih _ n' (eval_aligned o u n al ok.1 false) safe.2.2 ok.2.2
    refine ⟨z,?_,?_,fs.trans fr,a⟩
    · simpa only [Layered.block,evalBlock,List.length_cons,Nat.add_comm 1] using (Steps.atom o safe.1 safe.2.1).seq st
    · simpa only [Layered.block,code,Named.Stmt.rename,List.length_cons,Nat.add_comm 1] using
        (Steps.atom (o.rename slot) det (safe_renamed space al o ok.1 safe.2.1)).seq tr

theorem blockPhase {w E P} (space : ctl < w.hi) (os : Ops)
    (h : ∀ u, P u → safeBlock w os u ∧ touches E os u) : Phase w E (Layered.block os) P := by
  intro u n hu al
  obtain ⟨safe,fixed⟩ := h u hu
  obtain ⟨z,path,move,fr,eq⟩ := blockRun w E space os u n al safe fixed
  exact ⟨_,z,os.length,path,move,fr,eq⟩

theorem atomPhase {w E P} (space : ctl < w.hi) (o : I) (det : ∀ r, o.lower bank 0 ≠ .fairBit r)
    (h : ∀ u, P u → safeOp w u (o.lower bank 0) ∧ FixedAccess o u ∧
      number ((o.lower bank 0).writeAddress u) ∈ E) : Phase w E (op o) P := by
  intro u n hu al
  obtain ⟨safe,fix,owned⟩ := h u hu
  have d : ∀ r, (o.rename slot).lower bank 0 ≠ .fairBit r := by
    cases o <;> simp_all [Named.Op.rename,Named.Op.lower]
  refine ⟨_,_,1,Steps.atom o det safe,Steps.atom _ d (safe_renamed space al o fix safe),?_,
    eval_aligned o u n al fix false⟩
  intro i hi
  apply Op.eval_preserves
  intro eq
  exact hi (eq ▸ (movedWrite o al fix).symm ▸ owned)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
