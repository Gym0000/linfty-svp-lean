import LinftySVP.Layered.Impl.ReduceBasis.MVLayerMergedCreditV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork

/-! The whole layer loop (`repeatText`) at its actual count, along the same
run as `repeat_path`. Every non-final layer pays its threshold, done-scan
header and control from the preceding `stepReserve` (or the loop's entry
credit), and its own lower VEnum, insertion and child meters from the frozen
enumerate and insertion work (`next_count_merged`). The final collect of the
representatives is paid by the last layer: either from the `stepReserve` of
the last insertion (fuel exhausted), or from the second half of the last done
scan, which is complete when it succeeds (`done_true_work`). -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 12000

/-- A successful done scan visited a complete table: every slot paid a full
`arithmeticFee (width B)`. -/
theorem done_true_work {m r} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ)
    (ok : (C5.layerDone B A lo).out=true) : A.size*arithmeticFee (C5.width B) ≤ (C5.layerDone B A lo).work := by
  have action : (A.toList.foldlM (doneAction B lo) true : Run Bool)=C5.layerDone B A lo := by
    rw [Array.foldlM_toList]; unfold C5.layerDone; congr 1; funext x e; rcases e with _|⟨z,p⟩ <;> rfl
  have stuck (xs : List (Option (Coeff (r+1) × Bool))) : (xs.foldlM (doneAction B lo) false).out=false := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldlM_cons]
      rcases x with _|⟨z,p⟩
      · exact ih
      · exact ih
  have main (xs : List (Option (Coeff (r+1) × Bool))) (b : Bool) (h : (xs.foldlM (doneAction B lo) b).out=true) :
      xs.length*arithmeticFee (C5.width B) ≤ (xs.foldlM (doneAction B lo) b).work := by
    induction xs generalizing b with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldlM_cons] at h ⊢
      rw [C5.Run.work_bind]
      rcases x with _|⟨z,p⟩
      · exfalso
        change (xs.foldlM (doneAction B lo) false).out=true at h
        rw [stuck] at h; exact Bool.false_ne_true h
      · have tail := ih _ h
        have one : arithmeticFee (C5.width B) ≤ (doneAction B lo b (some (z,p))).work := by
          simp only [doneAction,C5.arithmetic,Run.work,List.map_nil,List.sum_nil,Nat.add_zero]
          exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 8)
        rw [List.length_cons,Nat.succ_mul]; omega
  rw [← action] at ok ⊢
  simpa using main A.toList true ok

theorem stop_work {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (A : Table (r+1)) (i k : ℕ)
    (ok : (C5.layerDone B A (lowerValue B i)).out=true) :
    (C5.layers B V (k+1) i A).work=(C5.layerDone B A (lowerValue B i)).work := by
  rw [stop_model B V A i k ok]; simp [Run.work,done_calls]

theorem go_work {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (A : Table (r+1)) (i k : ℕ)
    (ok : (C5.layerDone B A (lowerValue B i)).out=false) :
    (C5.layers B V (k+1) i A).work=(C5.layerDone B A (lowerValue B i)).work+(neighborResult B V i).work+
      (inserted B V i A).work+(C5.layers B V k (i+1) (inserted B V i A).out).work := by
  rw [go_model B V A i k ok]
  simp only [Run.work,List.map_append,List.sum_append,done_calls,List.map_nil,List.sum_nil]
  omega

/-- The `mov` of the output pointer and the ordered collect of the upper table. -/
def finalCost (r : ℕ) := 7+(30+11*r)*2^(r+1)
/-- The loop's entry credit: first threshold, first done-scan header, and the
loop/branch control of a stopping layer. -/
def loopEntry {m r} (B : Mat m (r+1)) := 90+60*controlWidth B+14*2^(r+1)

theorem reserve_split {m r} (B : Mat m (r+1)) :
    stepReserve B=finalCost r+(88+60*controlWidth B+14*2^(r+1)) := by
  unfold stepReserve finalCost; ring

theorem final_half {m r} (B : Mat m (r+1)) : 2*finalCost r ≤ 2^(r+1)*arithmeticFee (C5.width B) := by
  have w : r+1 ≤ C5.width B := by unfold C5.width; omega
  have big : 74+22*r ≤ arithmeticFee (C5.width B) := by
    have self := Nat.le_self_pow (by decide : 8≠0) (C5.width B+2)
    unfold arithmeticFee; omega
  have pos : 1 ≤ 2^(r+1) := Nat.one_le_two_pow
  have scaled := Nat.mul_le_mul_right (2^(r+1)) big
  unfold finalCost
  nlinarith [scaled,pos]

theorem repeat_count {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (rk : FullColRank B)
    (facets : Facets (initCols B) V) (nn : n=2^(r+1)) (k i : ℕ) (A : Table (r+1))
    (tab : Slots.At A tb a) (cap : A.size=n) (ops pk : ℕ) (idx : a index.val=(i : ℤ))
    (fuel : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) (limit : i+(k+1)≤layerFuel B) :
    Executed.count repeatText a+finalCost r ≤ (C5.layers B V (k+1) i A).work+loopEntry B := by
  induction k using Nat.strong_induction_on generalizing a i A ops pk with
  | h k ih =>
    let q := C5.layerDone B A (lowerValue B i)
    have on : 0 < a remaining.val := by rw [fuel]; positivity
    have il : i ≤ layerFuel B := by omega
    obtain ⟨b,lower,ab,lo⟩ := threshold_path h i idx
    have lowerC : Executed.count (seqs lowerParts) a ≤ 76+60*controlWidth B := threshold_count h rk i il idx
    have keep {a b : Memory} {Q : Finset ℕ} (f : SameOutside Q a b) (bank : Q⊆Face.bankArea) (safe : ∀ j∈activeRegs,j∉Q)
        (old : Frame B V p s vp tb n a) : Frame B V p s vp tb n b :=
      old.keep (H := ∅) (f.mono Finset.subset_union_left) bank (by simp) safe
    have hb := keep ab (by decide) (by decide) h
    have tabB := tab.keep ab (by decide)
    have cashB := cash.keep ab (by decide) (by decide)
    obtain ⟨c,done,bc,flagR,billed⟩ := done_path B (lowerValue B i) A hb.base.mat hb.wb hb.base.literals tabB
      hb.table (cap ▸ hb.slots) lo ops pk cashB
    have scan := scan_count B (lowerValue B i) A hb.base.mat hb.wb hb.base.literals tabB
      hb.table (cap ▸ hb.slots) lo ops pk cashB
    have occ := occupiedVisits_paid B (lowerValue B i) A hb.base.mat hb.wb hb.base.literals tabB
      hb.table (cap ▸ hb.slots) lo ops pk cashB
    change 2*occupiedVisits A b ≤ q.work at occ
    rw [cap,nn] at scan
    have ac : SameOutside (lowerRegs∪doneRegs) a c := (ab.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
    have hc := keep ac (by decide) (by decide) h
    have tableC := tab.keep ac (by decide)
    have pref := Physical.append (xs := lowerParts) (ys := [doneBody]) lower (done.seq (Physical.skip _))
    have entry {u} (br : Physical (.ifPos finished (op (.const remaining 0)) next) c u) : Physical iteration a u :=
      Physical.append (xs := lowerParts++[doneBody]) (ys := [.ifPos finished (op (.const remaining 0)) next]) pref (br.seq (Physical.skip _))
    have entryC {u} (br : Physical (.ifPos finished (op (.const remaining 0)) next) c u) :
        Executed.count iteration a=Executed.count (seqs lowerParts) a+Executed.count doneBody b+
          Executed.count (.ifPos finished (op (.const remaining 0)) next) c := by
      change Executed.count (seqs ((lowerParts++[doneBody])++[.ifPos finished (op (.const remaining 0)) next])) a=_
      rw [Executed.append_single_count (xs := lowerParts++[doneBody]) pref br,
        Executed.append_single_count (xs := lowerParts) lower done]
    change Executed.count (.whilePos remaining iteration) a+_ ≤ _
    cases eq : q.out with
    | true =>
      have yes : 0 < c finished.val := by change c finished.val=boolWord q.out at flagR; simp [flagR,eq,boolWord]
      let e := c.update 210 0
      have kill : Physical (op (.const remaining 0)) c e := Physical.instruction _ _ (by simp [Named.Op.lower])
      have br := Physical.yes (r := finished) (b := next) yes kill
      have one := entry br
      have offE : ¬0<(e.update ctl 1) remaining.val := by simp [e,remaining,Finsupp.update_apply,show ctl=256 from rfl]
      have cnt := Executed.whileMore on one (Physical.stop (a := iteration) (r := remaining) offE)
      rw [Executed.stop offE,entryC br,Executed.yes yes kill,Executed.atom _ _ (by simp [Named.Op.lower])] at cnt
      have full := done_true_work B A (lowerValue B i) eq
      rw [cap,nn] at full
      have fh := final_half B
      rw [stop_work B V A i k eq]
      change _ ≤ q.work+(90+60*controlWidth B+14*2^(r+1))
      change _ ≤ q.work at full
      omega
    | false =>
      have off : ¬0 < c finished.val := by change c finished.val=boolWord q.out at flagR; simp [flagR,eq,boolWord]
      let nxt := inserted B V i A
      have idxC := (ac _ (by decide)).trans idx
      have fuelC := (ac _ (by decide)).trans fuel
      obtain ⟨e,go,ce,he,tableE,capE,idxE,leftE,cashE⟩ := next_path hc i k idxC fuelC A tableC cap _ _ billed
      have nextC := next_count_merged hc i k idxC fuelC A tableC cap _ _ billed rk il facets
      have br := Physical.no (r := finished) (a := op (.const remaining 0)) off go
      have one := entry br
      have iterC := entryC br
      rw [Executed.no off go] at iterC
      have split := reserve_split B
      let b := (e.update ctl 1).update ctl 1
      have eb : SameOutside {ctl} e b := ((SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1).update (by decide) 1
      have fb := keep eb (by decide) (by decide) he
      have tabB := tableE.keep eb (by decide)
      have cb := cashE.keep eb (by decide) (by decide)
      have zb := (eb remaining.val (by decide)).trans leftE
      rw [go_work B V A i k eq]
      change _ ≤ q.work+_+_+_+(90+60*controlWidth B+14*2^(r+1))
      cases k with
      | zero =>
        have offB : ¬0<b remaining.val := by rw [zb]; decide
        have stop := Physical.stop (a := iteration) (r := remaining) (m := b) offB
        have cnt : Executed.count (.whilePos remaining iteration) a=3+Executed.count iteration a+
            Executed.count (.whilePos remaining iteration) b := Executed.whileMore on one stop
        rw [Executed.stop offB,iterC] at cnt
        have tail : (C5.layers B V 0 (i+1) (inserted B V i A).out).work=1 := by simp [C5.layers,C5.paid,Run.work]
        rw [tail]
        omega
      | succ j =>
        have rest := ih j (Nat.lt_succ_self _) fb (i+1) nxt.out tabB capE _ _
          ((eb index.val (by decide)).trans idxE) zb (by simpa [Walk.lastFee] using cb) (by omega)
        obtain ⟨u,tail,_,_,_,_,_⟩ := repeat_path fb j (i+1) nxt.out tabB capE _ _
          ((eb index.val (by decide)).trans idxE) zb (by simpa [Walk.lastFee] using cb)
        have cnt : Executed.count (.whilePos remaining iteration) a=3+Executed.count iteration a+
            Executed.count (.whilePos remaining iteration) b := Executed.whileMore on one tail
        rw [iterC] at cnt
        change Executed.count (.whilePos remaining iteration) b+_ ≤ _ at rest
        unfold loopEntry at rest
        change _ ≤ (C5.layers B V (j+1) (i+1) (inserted B V i A).out).work+_ at rest
        omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
