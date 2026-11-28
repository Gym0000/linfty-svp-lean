import LinftySVP.Layered.Impl.ReduceBasis.MVPopVisitsPaidV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumNeighborDebitV2
import LinftySVP.Layered.Proofs.C5.WorkBitsTrace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26
open private Executed.afterBody Executed.after_of from LinftySVP.Layered.Impl.ReduceBasis.MVScanEntriesV2
set_option maxRecDepth 12000

/-- Counts only Pop.body occurrences in the selected instruction path. A
successful extraction determines the next table and the next entry memory. -/
noncomputable def popInstructions : ℕ → Memory → ℕ
  | 0,_ => 0
  | k+1,a =>
    let b := Executed.afterBody Pop.body a
    Executed.count Pop.body a + if 0<b Pop.winner.val then
      popInstructions k ((Executed.afterBody extract b).update ctl 1) else 0

/-- Bounds the pop instructions above and below and charges the surrounding
instructions along the same sequence of selected extractions. -/
theorem repeat_accounts {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (k : ℕ) (A : Table d) (cap : A.size=n) (tab : Slots.At A tb a) (ops pk : ℕ)
    (fuel : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    2*popInstructions (k+1) a ≤ 2*(9+14*n)*(k+1)+popDebits B V t (k+1) A ∧
      popInstructions (k+1) a ≤ Executed.count repeatText a ∧
      Executed.count repeatText a+popDebits B V t (k+1) A ≤ popInstructions (k+1) a+
        (enumerateLoop B V t (k+1) A).work+3+(24+11*d)*(k+1) := by
  induction k using Nat.strong_induction_on generalizing a A ops pk with
  | h k ih =>
    let D := coreWrites d n zp dp tb
    let head := C5.popIndex B t A
    have on : 0 < a remaining.val := by rw [fuel]; positivity
    have sz : a slots.val=(A.size : ℤ) := cap ▸ h.cap
    obtain ⟨b,pop,ab,sel,paid⟩ := Pop.body_path B t A h.prices tab h.tablePtr sz ops pk cash
    obtain ⟨b',locate,loc⟩ := Pop.located_path h.prices A tab h.tablePtr sz
    have same := locate.same pop
    subst b'
    have popSub : Pop.writes⊆D := (show Pop.writes⊆coreRegs by decide).trans Finset.subset_union_left
    have hb := h.keep (ab.mono popSub)
    have tableB := tab.keep ab (by decide)
    have remB := (ab remaining.val (by decide)).trans fuel
    have ctlD : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈coreRegs)
    have bill := Pop.scan_funding B t A h.prices tab h.tablePtr sz ops pk cash
    rw [cap] at bill
    have samePop := Executed.after_of pop
    rcases event : head.out with _|⟨j,q,z⟩
    · have no : @Pop.Selected d b none := by simpa only [← show head=C5.popIndex B t A from rfl,event] using sel
      have off : ¬0 < b Pop.winner.val := by rw [show b Pop.winner.val=0 from no]; decide
      let c := (b.update 196 0).update ctl 1
      have set : Physical (op (.const remaining 0)) b (b.update 196 0) := Physical.instruction _ _ (by simp [Named.Op.lower])
      have branch := Physical.no (r := Pop.winner) (a := extract) off set
      have first := pop.seq (branch.seq (Physical.skip _))
      have tail := Physical.stop (r := remaining) (a := seqs [Pop.body,.ifPos Pop.winner extract (op (.const remaining 0))])
        (m := c.update ctl 1) (by simp [c,remaining,show ctl=256 from rfl,Finsupp.update_apply])
      change Physical (seqs [Pop.body,.ifPos Pop.winner Enum.extract (op (.const remaining 0))]) a c at first
      change (popIndex B t A).out=none at event
      have model : (enumerateLoop B V t (k+1) A).work=(popIndex B t A).work := by
        rw [C5.enumerateLoop,Run.work_bind,event]; simp [Pure.pure,C5.paid,Run.work]
      have front : Executed.count (seqs [Pop.body,.ifPos Pop.winner extract (op (.const remaining 0))]) a=Executed.count Pop.body a+4 := by
        rw [Executed.pair_count pop branch,Executed.no off set,Executed.atom _ _ (by simp [Named.Op.lower])]
      have stop : ¬0<(c.update ctl 1) remaining.val := by simp [c,remaining,show ctl=256 from rfl,Finsupp.update_apply]
      rw [popInstructions,samePop,ite_eq_right off,Nat.add_zero,popDebits,event,model,Nat.add_zero]
      change 2*Executed.count Pop.body a ≤ 2*(9+14*n)*(k+1)+(popIndex B t A).work ∧
        Executed.count Pop.body a ≤ Executed.count (.whilePos remaining _) a ∧
        Executed.count (.whilePos remaining _) a+_≤_
      rw [Executed.whileMore on first tail,front,Executed.stop stop]
      refine ⟨bill.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)) _),by omega,?_⟩
      rw [Nat.mul_succ (24+11*d) k]
      change _+((popIndex B t A).work+0)≤_
      omega
    · have selected : Pop.Selected b (some (j,q,z)) := event ▸ sel
      obtain ⟨idx,eqIdx,_,_⟩ := Enum.locate loc selected
      let ix : Fin A.size := ⟨j,(by (have := idx.isLt; omega))⟩
      have positive : 0 < b Pop.winner.val := by
        obtain ⟨_,_,ptr,high,pv,_⟩ := selected; rw [pv]; positivity
      obtain ⟨c,extract,bc,tableC,capC,leftC,billC⟩ := extract_path hb A cap tableB ix q z selected (cap ▸ loc)
        k _ _ remB paid
      have br := Physical.yes (r := Pop.winner) (b := op (.const remaining 0)) positive extract
      have first := pop.seq (br.seq (Physical.skip _))
      let e := c.update ctl 1
      have ef : SameOutside {ctl} c e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
      have ae := ((ab.mono popSub).trans bc).update ctlD 1
      let near := around B V t A j q z
      have tableE : Slots.At near.out tb e := tableC.keep ef (by decide)
      have remE := (ef remaining.val (by decide)).trans leftC
      change Physical (seqs [Pop.body,.ifPos Pop.winner Enum.extract (op (.const remaining 0))]) a c at first
      have front : Executed.count (seqs [Pop.body,.ifPos Pop.winner Enum.extract (op (.const remaining 0))]) a=
          Executed.count Pop.body a+(1+Executed.count Enum.extract b) := by
        rw [Executed.pair_count pop br,Executed.yes positive extract]
      change (popIndex B t A).out=some (j,q,z) at event
      have ex := extract_debit hb A cap tableB ix q z selected (cap ▸ loc) k _ _ remB paid
      change Executed.count Enum.extract b ≤ 20+11*d+near.work at ex
      have eq : (enumerateLoop B V t (k+1) A).work=(popIndex B t A).work+near.work+(enumerateLoop B V t k near.out).work := by
        rw [C5.enumerateLoop,Run.work_bind,event,Run.work_bind]
        exact (Nat.add_assoc ..).symm
      rw [popInstructions,samePop,ite_eq_left positive,Executed.after_of extract,popDebits,event,eq]
      change 2*(Executed.count Pop.body a+popInstructions k e) ≤
        2*(9+14*n)*(k+1)+((popIndex B t A).work+popDebits B V t k near.out) ∧
        Executed.count Pop.body a+popInstructions k e ≤ Executed.count (.whilePos remaining _) a ∧
        Executed.count (.whilePos remaining _) a+((popIndex B t A).work+popDebits B V t k near.out) ≤
          (Executed.count Pop.body a+popInstructions k e)+((popIndex B t A).work+near.work+(enumerateLoop B V t k near.out).work)+3+(24+11*d)*(k+1)
      cases k with
      | zero =>
        have off : ¬0<e remaining.val := by rw [show e remaining.val=0 from remE]; decide
        let tail := Physical.stop (r := remaining) (a := seqs [Pop.body,.ifPos Pop.winner Enum.extract (op (.const remaining 0))]) off
        rw [Executed.whileMore on first tail,front,Executed.stop off]
        simp only [popInstructions,popDebits,Nat.add_zero,Nat.zero_add,Nat.mul_one]
        refine ⟨bill,by omega,?_⟩
        change (3+(Executed.count Pop.body a+(1+Executed.count Enum.extract b))+3)+(popIndex B t A).work ≤
          Executed.count Pop.body a+((popIndex B t A).work+near.work+1)+3+(24+11*d)
        omega
      | succ l =>
        have c0 : Ledger e (ops+head.localOps+near.localOps) (max (max pk head.peak) near.peak) := by
          simpa [Walk.lastFee,head,near,around] using billC.keep ef (by decide) (by decide)
        obtain ⟨_,tail,_⟩ := repeat_path (h.keep ae) l near.out capC tableE _ _ remE c0
        obtain ⟨funded,observed,bound⟩ :=
          ih l (Nat.lt_succ_self _) (h.keep ae) near.out capC tableE _ _ remE c0
        change 2*popInstructions (l+1) e ≤ 2*(9+14*n)*(l+1)+popDebits B V t (l+1) near.out at funded
        change popInstructions (l+1) e ≤ Executed.count repeatText e at observed
        change Executed.count repeatText e+popDebits B V t (l+1) near.out ≤ popInstructions (l+1) e+
          (enumerateLoop B V t (l+1) near.out).work+3+(24+11*d)*(l+1) at bound
        rw [Executed.whileMore on first tail,front]
        refine ⟨?_,?_,?_⟩
        · rw [Nat.mul_succ (2*(9+14*n)) (l+1)]
          clear * - bill funded
          omega
        · change _ ≤ 3+(Executed.count Pop.body a+_)+Executed.count repeatText e
          omega
        · change (3+(Executed.count Pop.body a+_)+Executed.count repeatText e)+_ ≤ _
          rw [Nat.mul_succ (24+11*d) (l+1)]
          clear * - ex bound
          omega

theorem loop_pop_account {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (k : ℕ) (A : Table d) (cap : A.size=n) (tab : Slots.At A tb a) (ops pk : ℕ)
    (fuel : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    2*popInstructions (k+1) a ≤ 2*(9+14*n)*(k+1)+popDebits B V t (k+1) A ∧
      popInstructions (k+1) a ≤ Executed.count repeatText a := by
  obtain ⟨funded,observed,_⟩ := repeat_accounts h k A cap tab ops pk fuel cash
  exact ⟨funded,observed⟩

/-- Every pop of a full-rank enumeration is now funded as a real dense
scan, including scored pending records, all nonpending tags and all loop
control. The allocation uses only this run's pop debits. -/
theorem populated_pops_paid {m d B t V p s tp vp zp dp tb a} (h : @Frame m d B t V p s tp vp zp dp tb (2^d) a)
    (rk : FullColRank B) (facets : Facets B V) (z : Coeff d) (seed : InCell B 1 (t+position B z))
    (ops pk : ℕ) (fuel : a remaining.val=((2^d : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    let N := 2^d
    let A := (Array.replicate N (none : Option (Coeff d × Bool))).setIfInBounds (parity z) (some (z,true))
    Slots.At A tb a → popInstructions N a ≤ popDebits B V t N A ∧
      popInstructions N a ≤ Executed.count repeatText a := by
  intro N A arr
  have pos : 0<N := Nat.two_pow_pos _
  have k : N-1+1=N := by omega
  have sz : A.size=N := by simp [A]
  have initial : a remaining.val=((N-1+1 : ℕ) : ℤ) := by rw [k]; exact fuel
  have actual := loop_pop_account h (N-1) A sz arr ops pk initial cash
  rw [k] at actual
  have room : 2*(9+14*N)*N ≤ popDebits B V t N A := all_pop_credit B rk V facets t z seed
  change 2*popInstructions N a ≤ 2*(9+14*N)*N+popDebits B V t N A ∧ _ at actual
  exact ⟨by omega,actual.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
