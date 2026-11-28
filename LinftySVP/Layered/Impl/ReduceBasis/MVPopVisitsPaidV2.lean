import LinftySVP.Layered.Impl.ReduceBasis.MVPopNumericsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 12000

private theorem live_visit {m d} (B : Mat m d) (t : Point m) (i tableBase : ℕ) {p s tp a}
    (input : Prices B t p s tp a) (hi : 257<tableBase) (ptr : a table.val=(tableBase : ℤ))
    (ix : a 148=(i : ℤ)) (z : Coeff d) (slot : Slots.State a (Slots.atIndex tableBase d i) (some (z,true)))
    (r : Run (Best d)) (old : Selected a r.out) (meter : Ledger a r.localOps r.peak) :
    2*Executed.count visit a ≤ arithmeticFee (C5.width B+pwidth t+zwidth z) := by
  let k := Slots.atIndex tableBase d i
  have high : 257<k := by dsimp [k,Slots.atIndex]; omega
  obtain ⟨b,start,ab,bp⟩ := Slots.entry_path tableBase d i a 150 148 (by decide) ptr input.matrix.columns ix input.literals.2.1
  let os : Ops := [.load 151 150,.sub flag 151 one]
  let c := evalBlock os b
  have check := Physical.blockRun os b (by simp [os,Named.Op.lower])
  have bc := evalBlock_frame (d := ({151,47} : Finset ℕ)) (ops := os) (m := b) (by
    simp [os,flag,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let early : Finset ℕ := {47,48,150,151}
  have ac : SameOutside early a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have addr : b 150=(k : ℤ) := bp
  have word : b k=tag (some (z,true)) := (ab _ (by simp; omega)).trans (slot_tag slot)
  have oneV := (ab 45 (by decide)).trans input.literals.2.1
  have key : c flag.val=tag (some (z,true)) - 1 := by
    simp [c,os,flag,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addr,word,oneV]
  have price := input.keep ac (by decide) (by decide)
  have selected := selected_keep old ac (by decide) (by decide) (by decide) (by decide) (by decide)
  have bill := meter.keep ac (by decide) (by decide)
  have vec : CoeffAt c (k+1) z := Or.inr ⟨by omega,fun j =>
    (ac _ (by simp [early]; omega)).trans (slot.2 j)⟩
  have atSlot := (bc _ (by decide)).trans bp
  have index := (ac _ (by decide)).trans ix
  have cost := pending_paid B t z i k price high atSlot index vec r selected bill
  obtain ⟨v,go,_,_⟩ := pending_path B t z i k price high atSlot index vec r selected bill
  have on : 0<c flag.val := by norm_num [key,tag]
  let off := op (.add ledger ledger two)
  have arm := Physical.yes (b := off) on go
  change Physical (block os) b c at check
  have endPath := arm.seq (Physical.skip _)
  change 2*Executed.count (.seq (Slots.entry 150 148) (.seq (block os) (.seq (.ifPos flag pending off) .skip))) a ≤ _
  rw [Executed.seq start (check.seq endPath),Executed.seq check endPath,Executed.seq arm (Physical.skip _),Executed.skip,
    Executed.yes on go,Executed.block os b (by simp [os,Named.Op.lower])]
  change 2*(Executed.count (block _) a+(2+(1+Executed.count pending c+0))) ≤ _
  rw [Executed.block _ a (by simp [Named.Op.lower])]
  change 2*(3+(2+(1+Executed.count pending c+0))) ≤ _
  omega

theorem pendingVisits_paid {m d} (B : Mat m d) (t : Point m) (A : Table d) {p s tp base v}
    (src : Prices B t p s tp v) (tableAt : Slots.At A base v) (ptr : v table.val=(base : ℤ))
    (size : v slots.val=(A.size : ℤ)) (ops pk : ℕ) (meter : Ledger v ops pk) :
    2*pendingVisits A v ≤ (popIndex B t A).work := by
  let a := evalBlock (qset score 0 ++ [.const winner 0,.const index 0]) v
  let res := scanned B t A ops pk
  obtain ⟨_,_,_,entries_ok,_⟩ := scan_entries B t A src tableAt ptr size ops pk meter
  let entries := Executed.visitEntry visit a
  let costs (j : ℕ) := if tag A[j]?.join=2 then Executed.count visit (entries j) else 0
  have tally (k : ℕ) (inside : k≤A.size) : ops+2*(∑ j ∈ Finset.range k, costs j) ≤ (res k).localOps := by
    induction k with
    | zero => simp [res,scanned,initial]
    | succ k ih =>
      have prev := ih (by omega)
      let j : Fin A.size := ⟨k,by omega⟩
      obtain ⟨invar,ix,_⟩ := entries_ok j
      have price := src.keep invar.1 (by decide) (by decide)
      have tab := tableAt.keep invar.1 (by decide)
      have ix' : entries k 148=(k : ℤ) := ix
      have read : A[k]?.join=A[j] := by rw [Array.getElem?_eq_getElem j.isLt,Option.join_some]; rfl
      have nextEq := next B t A ops pk j
      change res (k+1)=update B t (res k) k A[j] at nextEq
      rw [Finset.sum_range_succ,nextEq,Nat.mul_add]
      rcases val : A[j] with _|⟨z,on⟩
      · have no : costs k=0 := by simp [costs,read,val,tag]
        change _ ≤ (res k).localOps+2
        rw [no]; omega
      · cases on with
        | false =>
          have no : costs k=0 := by simp [costs,read,val,tag]
          change _ ≤ (res k).localOps+2
          rw [no]; omega
        | true =>
          have pay := live_visit B t k base price tab.above ((invar.1 _ (by decide)).trans ptr)
            ix' z (val ▸ tab.entries j) (res k) invar.2.1 invar.2.2
          change 2*Executed.count visit (entries k) ≤ _ at pay
          have yes : costs k=Executed.count visit (entries k) := by simp [costs,read,val,tag]
          change _ ≤ (res k).localOps+arithmeticFee (C5.width B+pwidth t+zwidth z)
          rw [yes]; omega
  have endCost := tally A.size le_rfl
  have total := congrArg Run.localOps (full B t A ops pk)
  change (res A.size).localOps=ops+(popIndex B t A).localOps at total
  change ops+2*pendingVisits A v ≤ _ at endCost
  unfold Run.work
  omega

theorem scan_funding {m d} (B : Mat m d) (t : Point m) (A : Table d) {p s tp base v}
    (src : Prices B t p s tp v) (tableAt : Slots.At A base v) (ptr : v table.val=(base : ℤ))
    (size : v slots.val=(A.size : ℤ)) (ops pk : ℕ) (meter : Ledger v ops pk) :
    2*Executed.count body v ≤ 2*(9+14*A.size)+(popIndex B t A).work := by
  have scan := scan_count B t A src tableAt ptr size ops pk meter
  have val := pendingVisits_paid B t A src tableAt ptr size ops pk meter
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
