import LinftySVP.Layered.Impl.ReduceBasis.MVPopNumericsV2
import LinftySVP.Layered.Impl.ReduceBasis.MVPickFold

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5
open private SlideStraightCost.path from LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost

/-- A straight fragment has an actual successor on every concrete memory.
Only its instruction count is uniform here. -/
theorem straight_count {t : Text} {n} (price : SlideStraightCost.price t=some n) (a : Memory) :
    ∃ b, Physical t a b ∧ Executed.count t a ≤ n := by
  obtain ⟨b,bd,run⟩ := SlideStraightCost.path t a price
  obtain ⟨i,st,le⟩ := run bd.window bd.fits_window
  exact ⟨b,⟨{bd with steps := n},run⟩,Executed.of_steps st ▸ le⟩

namespace Pick
set_option maxRecDepth 10000

/-- The occurrence pays its strict comparison, the coefficient width, the
entire origin score and eleven instructions reserved for the surrounding fold. -/
theorem visit_debit {m d p s vp i : ℕ} {v : Memory} (B : Mat m d) (z : Coeff d) (positive : 0<d)
    (mat : BasisAt B p s v) (lit : Literals v) (ix : v 148=(i : ℤ))
    (fac : v facets.val=(vp : ℤ)) (hi : 257<vp) (vec : CoeffAt v (vp+i*d) z) :
    2*(11+Executed.count step v) ≤ arithmeticFee (width B+zwidth z) := by
  let ptr := vp+i*d
  let os : Ops := [.mul aux 148 rank,.add candidate facets aux]
  let a := evalBlock os v
  have enter := Physical.blockRun os v (by simp [os,Named.Op.lower])
  have va := evalBlock_frame (ops := os) (m := v) (d := ({49,147} : Finset ℕ)) (by
    simp [os,aux,candidate,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have ranked : v 161=(d : ℤ) := mat.columns
  have base : v 166=(vp : ℤ) := fac
  have pos : a candidate.val=(ptr : ℤ) := by
    simp [a,ptr,os,aux,candidate,rank,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,ranked,base]
  have la := local_literals (va.mono (by decide : ({49,147} : Finset ℕ)⊆locals 150)) lit
  have ma := mat.keepBank va (by decide) (by decide)
  have za := vec.bank va (by decide)
  have ctx : MetricInput B (0 : Point m) z zero candidate p s 0 ptr a := ⟨ma,Or.inl ⟨rfl,rfl⟩,za,la.1,pos,la⟩
  let W := C5.width B+zwidth z
  have wb : C5.width B ≤ W := Nat.le_add_right ..
  have wz : zwidth z ≤ W := Nat.le_add_left ..
  have floor : 3≤W := by dsimp [W,C5.width,zwidth]; omega
  have cost := score_count B 0 z zero candidate ctx (Or.inr rfl) (by decide) W wb wz (fun _ => by
    change Rational.Width 0 W; exact width_mono (show Rational.Width 0 1 from ⟨by decide,by decide⟩) (by omega))
  obtain ⟨b,score,ab,_⟩ := origin_score_path B z candidate ma za pos la (by decide)
  have zb := za.keep (by decide : 110≤257) ab
  have lb := local_literals ab la
  have rb := (ab _ (by decide : rank.val∉locals 110)).trans ma.columns
  have cp := (ab _ (by decide : candidate.val∉locals 110)).trans pos
  obtain ⟨c,widthRun,_,_⟩ := coeffWidth_path candidate 139 ptr z b (by decide) (by decide) (by decide) (by decide)
    lb rb cp zb
  have wcost := coeffWidth_count candidate 139 ptr z b (by decide) (by decide) (by decide) (by decide) lb rb cp zb
  let tail := seqs [op (.add widthArg MV.wb 139),charge,choose]
  obtain ⟨u,last,limit⟩ := straight_count (t := tail) (n := 20) (by rfl) c
  change 2*(11+Executed.count (.seq (block os) (.seq (scoreCode zero candidate) (.seq (coeffWidth candidate 139) tail))) v) ≤ _
  rw [Executed.seq enter (score.seq (widthRun.seq last)),Executed.seq score (widthRun.seq last),
    Executed.seq widthRun last,Executed.block os v (by simp [os,Named.Op.lower])]
  change 2*(11+(2+(Executed.count (scoreCode zero candidate) a+(Executed.count (coeffWidth candidate 139) b+Executed.count tail c)))) ≤ _
  have credit := score_vector_half (m := m) (W := W) z (by unfold C5.width at wb; omega)
    (by unfold C5.width at wb; omega) wz floor
  change _ ≤ arithmeticFee W
  omega

/-- A visit can also reserve part of its debit for work outside the fold.
Every visit pays its own comparison, score, and loop control. -/
theorem body_debit_with_reserve {m d p s vp : ℕ} {v : Memory} (B : Mat m d) (V : List (Coeff d)) (hd : 0<d)
    (mat : BasisAt B p s v) (wid : v wb.val=(width B : ℤ)) (lit : Literals v)
    (fac : v facets.val=(vp : ℤ)) (ct : v count.val=(V.length : ℤ))
    (hi : 257<vp) (vecs : ∀ j : Fin V.length, CoeffAt v (vp+j.val*d) V[j])
    (ops pk : ℕ) (meter : Ledger v ops pk) (extra : ℕ)
    (funded : ∀ z : Coeff d, 2*extra≤arithmeticFee (width B+zwidth z)) :
    extra+Executed.count body v ≤ (C5.pick B V).work + (if V=[] then 6+extra else 0) := by
  let S := scanned B V ops pk
  let F (j : ℕ) := (S j).localOps-(11+extra)*j
  let I (j : ℕ) (a : Memory) := SameOutside writes v a ∧ Chosen a (S j).out ∧ Ledger a (S j).localOps (S j).peak
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : I j a) : I j b :=
    ⟨h.1.trans (f.mono (by decide)),h.2.1.keep f (by decide) (by decide) (by decide) (by decide),h.2.2.keep f (by decide) (by decide)⟩
  have next (i : Fin V.length) : (S (i.val+1)).localOps=(S i.val).localOps+arithmeticFee (width B+zwidth V[i]) := by
    dsimp only [S]; rw [scanned_next]; rfl
  have reserve (z : Coeff d) : 11+extra ≤ arithmeticFee (width B+zwidth z) := by
    have cost := funded z
    have huge : 64 ≤ arithmeticFee (width B+zwidth z) :=
      Nat.le_mul_of_pos_right _ (pow_pos (by omega) 8)
    omega
  have enough (j : ℕ) (h : j≤V.length) : (11+extra)*j≤(S j).localOps := by
    induction j with
    | zero => simp
    | succ j ih =>
      let i : Fin V.length := ⟨j,by omega⟩
      rw [next i,Nat.mul_succ]
      exact Nat.add_le_add (ih (by omega)) (reserve V[i])
  have visit (i : Fin V.length) (a : Memory) (h : I i.val a) (ix : a 148=(i.val : ℤ))
      (_ : a 149=((V.length-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical step a b ∧ SameOutside visitWrites a b ∧ I (i.val+1) b ∧ F i.val+Executed.count step a≤F (i.val+1) := by
    have ma := mat.keepBank h.1 (by decide) (by decide)
    have la := local_literals (h.1.mono (by decide : writes⊆locals 256)) lit
    have fa := (h.1 _ (by decide : facets.val∉writes)).trans fac
    have z := (vecs i).keep (by decide : 256≤257) (h.1.mono (by decide))
    obtain ⟨b,run,fr,out,paid⟩ := visit_path B V[i] (S i.val) ma la ((h.1 _ (by decide)).trans wid) ix fa hi z h.2.1 h.2.2
    have item := visit_debit B V[i] hd ma la ix fa hi z
    have spare := funded V[i]
    have before := enough _ i.isLt.le
    refine ⟨b,run,fr,⟨h.1.trans (fr.mono (by decide)),?_,?_⟩,?_⟩
    · simpa only [S,scanned_next] using out
    · simpa only [S,scanned_next] using paid
    · dsimp only [F]; rw [next i,Nat.mul_succ]; omega
  let a := v.update 146 0
  have init : Physical (op (.const winner 0)) v a := Physical.instruction _ _ (by simp [Named.Op.lower])
  have fr : SameOutside {146} v a := (SameOutside.refl _ _).update (by decide : 146∈({146} : Finset ℕ)) _
  have start : I 0 a := ⟨fr.mono (by decide),by change a 146=0; simp [a],meter.keep fr (by decide) (by decide)⟩
  have num := (fr _ (by decide : count.val∉({146} : Finset ℕ))).trans ct
  have zeroA := (fr _ (by decide : (44 : ℕ)∉({146} : Finset ℕ))).trans lit.1
  have oneA := (fr _ (by decide : (45 : ℕ)∉({146} : Finset ℕ))).trans lit.2.1
  obtain ⟨u,loop,_,_,bd⟩ := Executed.times_bound_path 148 149 count step V.length I visitWrites F (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) stable visit a start num zeroA oneA
  change extra+Executed.count (.seq (op (.const winner 0)) (.seq (times 148 149 count step) .skip)) v ≤ _
  rw [Executed.seq init (loop.seq (Physical.skip _)),Executed.seq loop (Physical.skip _),Executed.skip,
    Executed.atom _ v (by simp [Named.Op.lower])]
  have zeroF : F 0=ops := by simp [F,S,scanned]
  rw [zeroF] at bd
  dsimp only [F,S] at bd; rw [full] at bd
  have slack := enough V.length le_rfl
  simp only [S,full] at slack
  rw [model]; simp only [Run.work,List.map_nil,List.sum_nil,Nat.add_zero]
  change ops+Executed.count (times 148 149 count step) a ≤
    5+5*V.length+(ops+(folded B V).localOps-(11+extra)*V.length) at bd
  change (11+extra)*V.length ≤ ops+(folded B V).localOps at slack
  change extra+(1+(Executed.count (times 148 149 count step) a+0)) ≤ _
  split
  · rename_i empty
    rw [empty] at bd ⊢
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] at bd
    omega
  · rename_i present
    have len := List.length_pos_iff.mpr present
    have room := Nat.le_mul_of_pos_right extra len
    change _ ≤ (folded B V).localOps
    rw [Nat.add_mul] at bd slack
    clear * - bd slack room len
    omega

/-- The physical selection fold pays its own setup and all control transfers
as soon as it has a candidate. The empty invocation uses six instructions. -/
theorem body_debit {m d p s vp : ℕ} {v : Memory} (B : Mat m d) (V : List (Coeff d)) (hd : 0<d)
    (mat : BasisAt B p s v) (wid : v wb.val=(width B : ℤ)) (lit : Literals v)
    (fac : v facets.val=(vp : ℤ)) (ct : v count.val=(V.length : ℤ))
    (hi : 257<vp) (vecs : ∀ j : Fin V.length, CoeffAt v (vp+j.val*d) V[j])
    (ops pk : ℕ) (meter : Ledger v ops pk) :
    Executed.count body v ≤ (C5.pick B V).work + (if V=[] then 6 else 0) := by
  simpa using body_debit_with_reserve B V hd mat wid lit fac ct hi vecs ops pk meter 0 (by simp)

end Pick
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
