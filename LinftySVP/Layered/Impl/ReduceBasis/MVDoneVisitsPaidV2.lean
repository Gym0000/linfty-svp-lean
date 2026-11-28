import LinftySVP.Layered.Impl.ReduceBasis.MVPopNumericsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit ArrayKernel C5
open private compareDone from LinftySVP.Layered.Impl.ReduceBasis.MVLayerDoneItem
set_option maxRecDepth 12000

private theorem live_done {m r} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) (tb p s : ℕ) (a : Memory) (i : Fin A.size)
    (mat : BasisAt B p s a) (wB : a wb.val=(C5.width B : ℤ)) (lit : Literals a) (tab : Slots.At A tb a)
    (ptr : a table.val=(tb : ℤ)) (ix : a 148=(i.val : ℤ)) (bound : Rational.Pair a 218 lo)
    (yes : Bool) (ops pk : ℕ) (done : a finished.val=boolWord yes) (cash : Ledger a ops pk)
    (z : Coeff (r+1)) (pendingTag : Bool) (entry : A[i]=some (z,pendingTag)) :
    2*Executed.count doneItem a ≤ arithmeticFee (C5.width B+zwidth z) := by
  let k := Slots.atIndex tb (r+1) i.val
  have hi : 257<k := by have := tab.above; dsimp [k,Slots.atIndex]; omega
  obtain ⟨b,loc,ab,whereAt⟩ := Slots.entry_path tb (r+1) i.val a 150 148 (by decide) ptr mat.columns ix lit.2.1
  let read : I := .load flag 150
  let c := (read.lower bank 0).eval b false
  have load := Physical.instruction read b (by simp [read,Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let base : Finset ℕ := {47,48,150}
  have ac : SameOutside base a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have bk := (ab k (by simp; omega)).trans (Pop.slot_tag (tab.entries i))
  have bp : b 150=(k : ℤ) := whereAt
  have tag : c flag.val=Pop.tag A[i] := by simp [c,read,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bp,bk]
  let move : I := .add 151 150 one
  let e := (move.lower bank 0).eval c false
  have first := Physical.instruction move c (by simp [move,Named.Op.lower])
  have ce : SameOutside {151} c e := (SameOutside.refl _ _).update (by decide : 151∈({151} : Finset ℕ)) _
  let K : Finset ℕ := {47,48,150,151}
  have ae : SameOutside K a e := (ac.mono (by decide)).trans (ce.mono (by decide))
  have pc := (bc _ (by decide)).trans bp
  have oneC := (ac 45 (by decide)).trans lit.2.1
  have zp : e 151=((k+1 : ℕ) : ℤ) := by simp [e,move,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pc,oneC]
  have old := (tab.keep ae (by decide)).entries i
  rw [entry] at old
  have vec : CoeffAt e (k+1) z := Or.inr ⟨by omega,old.2⟩
  have le := local_literals (ae.mono (by decide : K⊆locals 152)) lit
  obtain ⟨g,w,eg,zWidth⟩ := coeffWidth_path 151 139 (k+1) z e (by decide) (by decide) (by decide)
    (by decide) le ((ae _ (by decide)).trans mat.columns) zp vec
  let argOp : I := .add widthArg wb 139
  let f := (argOp.lower bank 0).eval g false
  have argExec := Physical.instruction argOp g (by simp [argOp,Named.Op.lower])
  have gf : SameOutside {154} g f := (SameOutside.refl _ _).update (by decide : 154∈({154} : Finset ℕ)) _
  let J := (K ∪ insert 139 (locals 67)) ∪ {154}
  have af : SameOutside J a f := ((ae.mono (by decide)).trans (eg.mono (by decide))).trans (gf.mono (by decide))
  have bw : g 152=(width B : ℤ) := (eg _ (by decide)).trans ((ae _ (by decide)).trans wB)
  change g 139=(zwidth z : ℤ) at zWidth
  have arg : f widthArg.val=((width B+zwidth z : ℕ) : ℤ) := by
    simp [f,argOp,widthArg,wb,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bw,zWidth]
  obtain ⟨u,bill,fu,paid⟩ := charge_path f _ ops pk arg (cash.keep af (by decide) (by decide))
    (local_literals (af.mono (by decide : J⊆locals 155)) lit)
  have before : SameOutside (J ∪ billWrites) a u := (af.mono Finset.subset_union_left).trans (fu.mono Finset.subset_union_right)
  have basisU : BasisAt B p s u := (mat.keep (by decide : 155≤160) (af.mono (by decide))).keepBank fu (by decide) (by decide)
  have vecU := ((vec.bank eg (by decide)).bank gf (by decide)).bank fu (by decide)
  obtain ⟨v,score,uv,val⟩ := origin_score_path B z 151 basisU vecU ((fu _ (by decide)).trans ((gf _ (by decide)).trans ((eg _ (by decide)).trans zp)))
    (local_literals (before.mono (by decide : J ∪ billWrites⊆locals 256)) lit) (by decide)
  have av : SameOutside ((J∪billWrites)∪locals 110) a v := (before.mono Finset.subset_union_left).trans (uv.mono Finset.subset_union_right)
  obtain ⟨y,cmp,vy,answer⟩ := compareDone v _ lo yes val (keepPair av (by decide) (by decide) bound) ((av _ (by decide)).trans done)
  have on : 0 < c flag.val := by cases pendingTag <;> norm_num [tag,entry,Pop.tag]
  let L := C5.width B+zwidth z
  have wb' : C5.width B≤L := by dsimp [L]; omega
  have wz' : zwidth z≤L := by dsimp [L]; omega
  have room : 3≤L := by dsimp [L,C5.width,zwidth]; omega
  have literalsU := local_literals (before.mono (by decide : J∪billWrites⊆locals 256)) lit
  have ptrU := (fu _ (by decide)).trans ((gf _ (by decide)).trans ((eg _ (by decide)).trans zp))
  have ctx : MetricInput B (0 : Point m) z zero 151 p s 0 (k+1) u :=
    ⟨basisU,Or.inl ⟨rfl,rfl⟩,vecU,literalsU.1,ptrU,literalsU⟩
  have sc := score_count B 0 z zero 151 ctx (Or.inr rfl) (by decide) L wb' wz' (fun i => by
    change Rational.Width 0 L
    exact width_mono (show Rational.Width 0 1 from ⟨by decide,by decide⟩) (by omega))
  have wc := coeffWidth_count 151 139 (k+1) z e (by decide) (by decide) (by decide) (by decide) le
    ((ae _ (by decide)).trans mat.columns) zp vec
  have fc := Executed.straight_bound bill (k := 11) (by rfl)
  have cc := Executed.straight_bound cmp (k := 6) (by rfl)
  change Physical (op read) _ c at load
  change Physical (op move) _ e at first
  change Physical (op argOp) _ f at argExec
  have last := cmp.seq (Physical.skip _)
  have p₁ := score.seq last
  have p₂ := bill.seq p₁
  have p₃ := argExec.seq p₂
  have p₄ := w.seq p₃
  let live := first.seq p₄
  let dead := block [inc ledger,.const finished 0]
  have branch := Physical.yes (b := dead) on live
  have tail := branch.seq (Physical.skip _)
  have amount : Executed.count doneItem a ≤ 40+scoreTime m (r+1) L+SlideMemory.vectorFee (r+1) (zwidth z) := by
    unfold doneItem
    change Executed.count (.seq (Slots.entry 150 148) (.seq (op read) (.seq (.ifPos flag
      (.seq (op move) (.seq (coeffWidth 151 139) (.seq (op argOp) (.seq charge (.seq (scoreCode zero 151)
       (.seq (qle metric lower .skip (op (.const finished 0))) .skip)))))) dead) .skip))) a ≤ _
    rw [Executed.seq loc (load.seq tail),Executed.seq load tail,Executed.seq branch (Physical.skip _),
      Executed.skip,Executed.yes on live,Executed.seq first p₄,Executed.seq w p₃,Executed.seq argExec p₂,
      Executed.seq bill p₁,Executed.seq score last,Executed.seq cmp (Physical.skip _),Executed.skip,
      Executed.atom _ _ (by simp [read,Named.Op.lower]),Executed.atom _ _ (by simp [move,Named.Op.lower]),
      Executed.atom _ _ (by simp [argOp,Named.Op.lower])]
    change Executed.count (block _) a+_ ≤ _
    rw [Executed.block _ a (by simp [Named.Op.lower])]
    change 3+(1+(1+(1+(_+(1+(_+(_+(_+0))))))+0)) ≤ _
    omega
  have pay := score_vector_half (m := m) (W := L) z (by unfold C5.width at wb'; omega) (by unfold C5.width at wb'; omega) wz' room
  exact (Nat.mul_le_mul_left 2 amount).trans pay

theorem occupiedVisits_paid {m r} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) {tb p s v}
    (mat : BasisAt B p s v) (wB : v wb.val=(C5.width B : ℤ)) (lit : Literals v) (tab : Slots.At A tb v)
    (ptr : v table.val=(tb : ℤ)) (n : v slots.val=(A.size : ℤ)) (bound : Rational.Pair v 218 lo)
    (ops pk : ℕ) (cash : Ledger v ops pk) :
    2*occupiedVisits A v ≤ (layerDone B A lo).work := by
  let a := v.update 220 1
  let S := donePrefix B lo A ops pk
  obtain ⟨_,_,_,entries_ok,_⟩ := scan_entries B lo A mat wB lit tab ptr n bound ops pk cash
  let entries := Executed.visitEntry doneItem a
  let cost (i : ℕ) := if (A[i]?.join).isSome then Executed.count doneItem (entries i) else 0
  have tally (k : ℕ) (inside : k≤A.size) : ops+2*(∑ j ∈ Finset.range k, cost j) ≤ (S k).localOps := by
    induction k with
    | zero => simp [S,donePrefix]
    | succ k ih =>
      let j : Fin A.size := ⟨k,by omega⟩
      obtain ⟨hold,ix,_⟩ := entries_ok j
      have tableNow := tab.keep hold.1 (by decide)
      have read : A[k]?.join=A[j] := by rw [Array.getElem?_eq_getElem j.isLt,Option.join_some]; rfl
      have nxt := done_succ B lo A ops pk j
      change S (k+1)=_ at nxt
      rw [Finset.sum_range_succ,nxt,Nat.mul_add]
      rcases cell : A[j] with _|⟨z,b⟩
      · have free : cost k=0 := by simp [cost,read,cell]
        rw [free]; change _ ≤ (S k).localOps+1; omega
      · have pay := live_done B lo A tb p s _ j (mat.keepBank hold.1 (by decide) (by decide))
          ((hold.1 _ (by decide)).trans wB) (local_literals (hold.1.mono (by decide : doneRegs⊆locals 256)) lit)
          tableNow ((hold.1 _ (by decide)).trans ptr) ix (keepPair hold.1 (by decide) (by decide) bound)
          _ _ _ hold.2.1 hold.2.2 z b cell
        change 2*Executed.count doneItem (entries k) ≤ _ at pay
        have live : cost k=Executed.count doneItem (entries k) := by simp [cost,read,cell]
        rw [live]; change _ ≤ (S k).localOps+arithmeticFee (C5.width B+zwidth z); omega
  have finish := tally A.size le_rfl
  have total := congrArg Run.localOps (done_model B lo A ops pk)
  change (S A.size).localOps=ops+(layerDone B A lo).localOps at total
  change ops+2*occupiedVisits A v ≤ _ at finish
  unfold Run.work
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
