import LinftySVP.Layered.Impl.ReduceBasis.MVLayerNext

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def loopRegs := lowerRegs ∪ doneRegs ∪ nextRegs
def loopWrites (tb m r n : ℕ) := loopRegs∪nextHeap tb m r n
def repeatText := Named.Stmt.whilePos remaining iteration

theorem stop_model {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (A : Table (r+1)) (i k : ℕ)
    (ok : (C5.layerDone B A (lowerValue B i)).out=true) :
    let q := C5.layerDone B A (lowerValue B i)
    C5.layers B V (k+1) i A=⟨A,q.localOps,[],q.peak⟩ := by
  simp [C5.layers,← show lowerValue B i=(i : ℚ)^2*gsSq B (Fin.last r) from rfl,Bind.bind,ok,done_calls,Pure.pure,paid]

theorem go_model {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (A : Table (r+1)) (i k : ℕ)
    (ok : (C5.layerDone B A (lowerValue B i)).out=false) :
    let done := C5.layerDone B A (lowerValue B i)
    let enum := neighborResult B V i
    let add := inserted B V i A
    let tail := C5.layers B V k (i+1) add.out
    C5.layers B V (k+1) i A=⟨tail.out,done.localOps+enum.localOps+add.localOps+tail.localOps,
      enum.calls++add.calls++tail.calls,max (max (max done.peak enum.peak) add.peak) tail.peak⟩ := by
  simp [C5.layers,← show lowerValue B i=(i : ℚ)^2*gsSq B (Fin.last r) from rfl,Bind.bind,ok,done_calls,Pure.pure,
    paid,neighborResult,inserted,targetValue,Nat.add_assoc,max_assoc,List.append_assoc]

theorem insert_calls {m r} (B : Mat m (r+1)) (i : ℕ) (A : Table (r+1)) (L : List (Coeff r)) :
    (L.foldlM (C5.layerInsert B i) A).calls=[] := by
  induction L generalizing A with
  | nil => rfl
  | cons x xs ih => rw [List.foldlM_cons]; simp [Bind.bind,insert_model,C5.arithmetic,ih]

theorem empty_calls {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (f i : ℕ) (A : Table (r+1)) :
    (C5.layers B V f i A).calls=[] := by
  induction f generalizing i A with
  | zero => rfl
  | succ k ih =>
    cases eq : (C5.layerDone B A (lowerValue B i)).out with
    | true => rw [stop_model B V A i k eq]
    | false => rw [go_model B V A i k eq]; simp [inserted,neighborResult,Enum.model,Enum.from_model,insert_calls,ih]

set_option maxHeartbeats 850000 in
theorem repeat_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (k i : ℕ) (A : Table (r+1))
    (tab : Slots.At A tb a) (cap : A.size=n) (ops pk : ℕ) (idx : a index.val=(i : ℤ))
    (fuel : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    let result := C5.layers B V (k+1) i A
    ∃ u, Physical repeatText a u ∧ SameOutside (loopWrites tb m r n) a u ∧ Frame B V p s vp tb n u ∧ Slots.At result.out tb u ∧
      result.out.size=n ∧ Ledger u (ops+result.localOps) (max pk result.peak) := by
  induction k using Nat.strong_induction_on generalizing a i A ops pk with
  | h k ih =>
    intro result
    let D := loopWrites tb m r n
    let q := C5.layerDone B A (lowerValue B i)
    have push {Q : Finset ℕ} (sub : Q⊆loopRegs) : Q⊆D := sub.trans Finset.subset_union_left
    have on : 0 < a remaining.val := by rw [fuel]; positivity
    obtain ⟨b,lower,ab,lo⟩ := threshold_path h i idx
    have keep {a b : Memory} {Q : Finset ℕ} (f : SameOutside Q a b) (bank : Q⊆Face.bankArea) (safe : ∀ j∈activeRegs,j∉Q)
        (old : Frame B V p s vp tb n a) : Frame B V p s vp tb n b :=
      old.keep (H := ∅) (f.mono Finset.subset_union_left) bank (by simp) safe
    have hb := keep ab (by decide) (by decide) h
    obtain ⟨c,done,bc,flagR,billed⟩ := done_path B (lowerValue B i) A hb.base.mat hb.wb hb.base.literals (tab.keep ab (by decide))
      hb.table (cap ▸ hb.slots) lo ops pk (cash.keep ab (by decide) (by decide))
    have ac : SameOutside (lowerRegs∪doneRegs) a c := (ab.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
    have hc := keep ac (by decide) (by decide) h
    have tableC := tab.keep ac (by decide)
    have pref := Physical.append (xs := lowerParts) (ys := [doneBody]) lower (done.seq (Physical.skip _))
    have entry {u} (br : Physical (.ifPos finished (op (.const remaining 0)) next) c u) : Physical iteration a u :=
      Physical.append (xs := lowerParts++[doneBody]) (ys := [.ifPos finished (op (.const remaining 0)) next]) pref (br.seq (Physical.skip _))
    have ca : SameOutside D a c := ac.mono (push (by decide))
    have ctlD : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈loopRegs)
    cases eq : q.out with
    | true =>
      have yes : 0 < c finished.val := by change c finished.val=boolWord q.out at flagR; simp [flagR,eq,boolWord]
      let e := c.update 210 0
      have kill : Physical (op (.const remaining 0)) c e := Physical.instruction _ _ (by simp [Named.Op.lower])
      have one := entry (Physical.yes (r := finished) (b := next) yes kill)
      have endRun := Physical.more on one (Physical.stop (a := iteration) (r := remaining)
        (m := e.update ctl 1) (by simp [e,remaining,Finsupp.update_apply,show ctl=256 from rfl]))
      let W : Finset ℕ := {210,ctl}
      have f : SameOutside W c (((e.update ctl 1).update ctl 1)) := (((SameOutside.refl _ _).update
        (by decide : 210∈W) 0).update (by decide : ctl∈W) 1).update (by decide) 1
      rw [show result=C5.layers B V (k+1) i A from rfl,stop_model B V A i k eq]
      exact ⟨_,endRun,ca.trans (f.mono (push (by decide))),keep f (by decide) (by decide) hc,tableC.keep f (by decide),cap,
        billed.keep f (by decide) (by decide)⟩
    | false =>
      have off : ¬0 < c finished.val := by change c finished.val=boolWord q.out at flagR; simp [flagR,eq,boolWord]
      let nxt := inserted B V i A
      obtain ⟨e,go,ce,he,tableE,capE,idxE,leftE,cashE⟩ := next_path hc i k ((ac _ (by decide)).trans idx) ((ac _ (by decide)).trans fuel)
        A tableC cap _ _ billed
      have one := entry (Physical.no (r := finished) (a := op (.const remaining 0)) off go)
      let b := (e.update ctl 1).update ctl 1
      have eb : SameOutside {ctl} e b := ((SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1).update (by decide) 1
      have ab' := (ca.trans (ce.mono (Finset.union_subset_union (by decide : nextRegs⊆loopRegs) (by rfl)))).trans
        (eb.mono (Finset.singleton_subset_iff.mpr ctlD))
      have fb := keep eb (by decide) (by decide) he
      have tabB := tableE.keep eb (by decide)
      have cb := cashE.keep eb (by decide) (by decide)
      have zb := (eb remaining.val (by decide)).trans leftE
      cases k with
      | zero =>
        have stop := Physical.stop (a := iteration) (r := remaining) (m := b) (by rw [zb]; decide)
        let reset := (SameOutside.refl ({ctl} : Finset ℕ) b).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
        rw [show result=C5.layers B V (0+1) i A from rfl,go_model B V A i 0 eq]
        refine ⟨_,Physical.more on one stop,ab'.update ctlD 1,keep reset (by decide) (by decide) fb,tabB.keep reset (by decide),capE,?_⟩
        simpa [C5.layers,C5.paid,Walk.lastFee,Nat.add_assoc,max_assoc] using cb.keep reset (by decide) (by decide)
      | succ j =>
        obtain ⟨u,tail,bu,fr,out,size,paid⟩ := ih j (Nat.lt_succ_self _) fb (i+1) nxt.out tabB capE _ _
          ((eb index.val (by decide)).trans idxE) zb (by simpa [Walk.lastFee] using cb)
        rw [show result=C5.layers B V (j+1+1) i A from rfl,go_model B V A i (j+1) eq]
        exact ⟨u,Physical.more on one tail,ab'.trans bu,fr,out,size,by simpa only [nxt,Nat.add_assoc,max_assoc] using paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
