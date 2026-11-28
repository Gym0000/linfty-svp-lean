import LinftySVP.Layered.Impl.ReduceBasis.MVEnumExtract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def around {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (A : Table d) (j : ℕ) (q : ℚ) (z : Coeff d) :=
  V.foldlM (C5.relax B t z q) (A.setIfInBounds j (some (z,false)))

theorem stopped_model {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (k : ℕ) (A : Table d)
    (h : (C5.popIndex B t A).out=none) :
    C5.enumerateLoop B V t (k+1) A=⟨A,(C5.popIndex B t A).localOps,[],(C5.popIndex B t A).peak⟩ := by
  simp [C5.enumerateLoop,Bind.bind,Pure.pure,paid,h,Pop.no_calls]

theorem more_model {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (k : ℕ) (A : Table d)
    (j : ℕ) (q : ℚ) (z : Coeff d) (h : (C5.popIndex B t A).out=some (j,q,z)) :
    let p := C5.popIndex B t A
    let n := around B V t A j q z
    let r := C5.enumerateLoop B V t k n.out
    C5.enumerateLoop B V t (k+1) A=⟨r.out,p.localOps+n.localOps+r.localOps,n.calls++r.calls,max (max p.peak n.peak) r.peak⟩ := by
  simp [C5.enumerateLoop,Bind.bind,Pure.pure,paid,h,Pop.no_calls,around,Nat.add_assoc,max_assoc]

theorem around_calls {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (A : Table d)
    (j : ℕ) (q : ℚ) (z : Coeff d) : (around B V t A j q z).calls=[] := by
  suffices f : ∀ X : Table d, (V.foldlM (C5.relax B t z q) X).calls=[] from f _
  induction V with
  | nil => intro X; rfl
  | cons v vs ih =>
    intro X; rw [List.foldlM_cons]
    simp [Bind.bind,Relax.model_eq,C5.arithmetic,ih]

theorem loop_calls {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (k : ℕ) (A : Table d) :
    (C5.enumerateLoop B V t k A).calls=[] := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rcases h : (C5.popIndex B t A).out with _|⟨j,q,z⟩
    · simp [stopped_model B V t k A h]
    · simp [more_model B V t k A j q z h,around_calls,ih]

def repeatText := Named.Stmt.whilePos remaining (seqs [Pop.body,.ifPos Pop.winner extract (op (.const remaining 0))])

theorem repeat_path {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (k : ℕ) (A : Table d) (cap : A.size=n) (tab : Slots.At A tb a) (ops pk : ℕ)
    (fuel : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    let r := C5.enumerateLoop B V t (k+1) A
    ∃ b, Physical repeatText a b ∧ SameOutside (coreWrites d n zp dp tb) a b ∧ Slots.At r.out tb b ∧
      r.out.size=n ∧ Ledger b (ops+r.localOps) (max pk r.peak) := by
  induction k using Nat.strong_induction_on generalizing a A ops pk with
  | h k ih =>
    intro r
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
    have ctlD : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈coreRegs)
    rcases event : head.out with _|⟨j,q,z⟩
    · have no : @Pop.Selected d b none := by simpa only [← show head=C5.popIndex B t A from rfl,event] using sel
      have off : ¬0 < b Pop.winner.val := by rw [show b Pop.winner.val=0 from no]; decide
      let c := (b.update 196 0).update ctl 1
      have set : Physical (op (.const remaining 0)) b (b.update 196 0) := Physical.instruction _ _ (by simp [Named.Op.lower])
      have first := pop.seq ((Physical.no (r := Pop.winner) (a := extract) off set).seq (Physical.skip _))
      have f0 : SameOutside {196,ctl} b c := ((SameOutside.refl _ _).update (by decide : 196∈({196,ctl} : Finset ℕ)) 0).update (by decide : ctl∈({196,ctl} : Finset ℕ)) 1
      have f := (f0.update (by decide : ctl∈({196,ctl} : Finset ℕ)) 1).update (by decide : ctl∈({196,ctl} : Finset ℕ)) 1
      have endRun := Physical.more on first (Physical.stop (r := remaining) (a := seqs [Pop.body,.ifPos Pop.winner extract (op (.const remaining 0))]) (by simp [c,remaining,show ctl=256 from rfl,Finsupp.update_apply]))
      rw [show r=C5.enumerateLoop B V t (k+1) A from rfl,stopped_model B V t k A event]
      exact ⟨_,endRun,(ab.mono popSub).trans (f.mono ((show ({196,ctl} : Finset ℕ)⊆coreRegs by decide).trans Finset.subset_union_left)),
        tableB.keep f (by decide),cap,paid.keep f (by decide) (by decide)⟩
    · have selected : Pop.Selected b (some (j,q,z)) := event ▸ sel
      obtain ⟨idx,eqIdx,_,_⟩ := Enum.locate loc selected
      let ix : Fin A.size := ⟨j,(by (have := idx.isLt; omega))⟩
      have positive : 0 < b Pop.winner.val := by
        obtain ⟨_,_,ptr,high,pv,_⟩ := selected; rw [pv]; positivity
      obtain ⟨c,extract,bc,tableC,capC,leftC,billC⟩ := extract_path hb A cap tableB ix q z selected (cap ▸ loc)
        k _ _ ((ab remaining.val (by decide)).trans fuel) paid
      have first := pop.seq ((Physical.yes (r := Pop.winner) (b := op (.const remaining 0)) positive extract).seq (Physical.skip _))
      let e := c.update ctl 1
      have ef : SameOutside {ctl} c e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
      have ae := ((ab.mono popSub).trans bc).update ctlD 1
      let near := around B V t A j q z
      have tableE : Slots.At near.out tb e := tableC.keep ef (by decide)
      have cashE := billC.keep ef (by decide) (by decide)
      have remE := (ef remaining.val (by decide)).trans leftC
      cases k with
      | zero =>
        have done := Physical.stop (a := seqs [Pop.body,.ifPos Pop.winner Enum.extract (op (.const remaining 0))])
          (r := remaining) (m := e) (by rw [remE]; decide)
        let close := (SameOutside.refl ({ctl} : Finset ℕ) e).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
        rw [show r=C5.enumerateLoop B V t (0+1) A from rfl,more_model B V t 0 A j q z event]
        refine ⟨_,Physical.more on first done,ae.update ctlD 1,tableE.keep close (by decide),capC,?_⟩
        simpa [C5.enumerateLoop,C5.paid,around,Walk.lastFee,Nat.add_assoc,max_assoc] using cashE.keep close (by decide) (by decide)
      | succ l =>
        have c0 : Ledger e (ops+head.localOps+near.localOps) (max (max pk head.peak) near.peak) := by simpa [Walk.lastFee,head,near,around] using cashE
        obtain ⟨u,run,eu,out,cap',meter⟩ := ih l (Nat.lt_succ_self _) (h.keep ae) near.out capC tableE _ _ remE c0
        rw [show r=C5.enumerateLoop B V t (l+1+1) A from rfl,more_model B V t (l+1) A j q z event]
        refine ⟨u,Physical.more on first run,ae.trans eu,out,cap',?_⟩
        simpa only [near,head,Nat.add_assoc,max_assoc] using meter

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
