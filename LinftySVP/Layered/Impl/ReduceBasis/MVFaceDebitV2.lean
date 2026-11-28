import LinftySVP.Layered.Impl.ReduceBasis.MVRatioDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceFold

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

/-- Charge five counter instructions per visit and retain an explicit amount
per occurrence. Even an empty loop pays its two setup instructions and guard. -/
theorem Executed.times_charged {i k nReg : R} {t : Text} {n : ℕ} {I : ℕ → Memory → Prop} {D : Finset ℕ}
    (F : ℕ → ℕ) (reserve : ℕ) (allow : ∀ j : Fin n, F j.val+(5+reserve) ≤ F (j.val+1))
    (ik : i.val≠k.val) (il : i.val≠nReg.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉D) (fk : k.val∉D) (fo : 45∉D)
    (stable : ∀ j {u v}, SameOutside (cursors i k) u v → I j u → I j v)
    (step : ∀ j : Fin n, ∀ a, I j.val a → a i.val=(j.val : ℤ) → a k.val=((n-j.val : ℕ) : ℤ) → a 45=1 →
      ∃ b, Physical t a b ∧ SameOutside D a b ∧ I (j.val+1) b ∧ F j.val+(5+reserve)+Executed.count t a ≤ F (j.val+1))
    (a : Memory) (start : I 0 a) (num : a nReg.val=(n : ℤ)) (zeroA : a 44=0) (oneA : a 45=1) :
    F 0+Executed.count (times i k nReg t) a+reserve*n ≤ 5+F n := by
  have balance (j : ℕ) (hj : j≤n) : (5+reserve)*j ≤ F j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (allow ⟨j,by omega⟩)
  let G (j : ℕ) := F j-(5+reserve)*j
  have paid := Executed.times_bound i k nReg t n I D G ik il hi hk fi fk fo stable (by
    intro j a h ix left one
    obtain ⟨b,go,fr,hb,cost⟩ := step j a h ix left one
    refine ⟨b,go,fr,hb,?_⟩
    have hj := balance _ j.isLt.le
    dsimp only [G]; rw [Nat.mul_succ]; omega) a start num zeroA oneA
  have endN := balance n le_rfl
  dsimp only [G] at paid
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_mul] at paid endN
  omega

theorem metric_and_vector_debit {d w n} (z : Coeff d) (metric : 4*n ≤ arithmeticFee w) (zw : zwidth z≤w) :
    2*(40+n+SlideMemory.vectorFee d (zwidth z)) ≤ arithmeticFee w := by
  let X := w+2
  have x : 2≤X := by dsimp [X]; omega
  have vector := SlideMemory.meter_polynomial (.vector 0 0 0 z)
  change (3+(3+(3+(SlideMemory.vectorFee d (zwidth z)+(3+0)))))+10 ≤ 100*(zwidth z+2)^3 at vector
  have scale := vector.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right zw 2) 3))
  have room : 600*X^3 ≤ arithmeticFee w := by
    calc _ ≤ (64*X^5)*X^3 := Nat.mul_le_mul_right _ (by have h := Nat.pow_le_pow_left x 5; norm_num at h; omega)
         _ = _ := by change _=64*X^8; ring
  have nonzero := Nat.one_le_pow 3 X (by omega)
  change _ ≤ 100*X^3 at scale
  omega

namespace Face
set_option maxRecDepth 9000

theorem visit_debit {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (i : Fin V.length)
    {p s tp vp a} (input : Input B t V p s tp vp a) (ix : a 136=(i.val : ℤ)) :
    2*(13+Executed.count visit a) ≤ arithmeticFee (width B+pwidth t+zwidth V[i]) := by
  let z := V[i]
  let ptr := vp+i.val*d
  let ops : Ops := [.mul 138 136 rank,.add 138 facets 138]
  let b := evalBlock ops a
  have start := Physical.blockRun ops a (by simp [ops,Named.Op.lower])
  have ab := evalBlock_frame (d := ({138} : Finset ℕ)) (m := a) (ops := ops) (by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have ctx := input.keep (ab.mono (by decide))
  have base : b 138=(ptr : ℤ) := by
    have a161 : a 161=(d : ℤ) := input.matrix.columns
    have a166 : a 166=(vp : ℤ) := input.listPtr
    simp [b,ops,rank,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,a161,a166,ptr]
  have mat : MetricInput B t z target 138 p s tp ptr b := ⟨ctx.matrix,ctx.point,ctx.vecs i,ctx.pointPtr,base,ctx.literals⟩
  let W := C5.width B+pwidth t+zwidth z
  have wb : C5.width B≤W := by dsimp [W]; omega
  have wt : pwidth t≤W := by dsimp [W]; omega
  have wz : zwidth z≤W := by dsimp [W]; omega
  have cap := ratio_count B t z target 138 mat (by decide) (by decide) W wb wt wz
  obtain ⟨c,path,bc,_⟩ := ratio_path B t z target 138 mat (by decide) (by decide)
  have oldC := input.keep ((ab.mono (by decide)).trans (bc.mono (by decide)))
  have cp := (bc 138 (by decide)).trans base
  obtain ⟨e,wide,_,_⟩ := coeffWidth_path 138 139 ptr z c (by decide) (by decide) (by decide) (by decide)
    oldC.literals oldC.matrix.columns cp (oldC.vecs i)
  have wc := coeffWidth_count 138 139 ptr z c (by decide) (by decide) (by decide) (by decide)
    oldC.literals oldC.matrix.columns cp (oldC.vecs i)
  let tail := seqs [block [.add widthArg MV.wb MV.wt,.add widthArg widthArg 139],charge,
    qlt ratio MV.metric (block (qmov ratio MV.metric ++ [mov winner 138])) .skip]
  obtain ⟨_,safe,tc⟩ := straight_count (t := tail) (n := 20) rfl e
  change 2*(13+Executed.count (.seq (block ops) (.seq (ratioCode target 138) (.seq (coeffWidth 138 139) tail))) a)≤_
  rw [Executed.seq start (path.seq (wide.seq safe)),Executed.seq path (wide.seq safe),Executed.seq wide safe,
    Executed.block ops _ (by simp [ops,Named.Op.lower])]
  have bill := metric_and_vector_debit z (ratio_quarter m d W (by unfold C5.width at wb; omega) (by unfold C5.width at wb; omega)
    (by dsimp [W,C5.width,zwidth,pwidth]; omega)) wz
  change 2*(13+(2+(_+(_+_)))) ≤ arithmeticFee W
  omega

/-- Each candidate occurrence pays for its actual ratio and update. The
rank-zero empty-facet walk has an exact eight-step call to this body. -/
theorem body_debit {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) {p s tp vp v}
    (input : Input B t V p s tp vp v) (ops pk : ℕ) (meter : Ledger v ops pk) :
    Executed.count body v ≤ (C5.face B t V).work + (if V=[] then 8 else 0) := by
  classical
  let S := scanned B t V ops pk
  let F (j : ℕ) := (S j).localOps
  let I (j : ℕ) (a : Memory) := SameOutside writes v a ∧ Selected (S j).out a ∧ Ledger a (F j) (S j).peak
  have stable (j : ℕ) {a b : Memory} (fr : SameOutside (cursors 136 137) a b) (h : I j a) : I j b :=
    ⟨h.1.trans (fr.mono (by decide)),h.2.1.keep fr (by decide) (by decide) (by decide) (by decide),h.2.2.keep fr (by decide) (by decide)⟩
  have next (i : Fin V.length) : F (i.val+1)=F i.val+arithmeticFee (width B+pwidth t+zwidth V[i]) := by
    dsimp only [F,S]; rw [scanned_next]; rfl
  have allow (i : Fin V.length) : F i.val+(5+8)≤F (i.val+1) := by
    rw [next i]
    have h := Nat.one_le_pow 8 (width B+pwidth t+zwidth V[i]+2) (by omega)
    unfold arithmeticFee; omega
  have step (i : Fin V.length) (a : Memory) (h : I i.val a) (ix : a 136=(i.val : ℤ))
      (_ : a 137=((V.length-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ I (i.val+1) b ∧ F i.val+(5+8)+Executed.count visit a≤F (i.val+1) := by
    have ctx := input.keep h.1
    obtain ⟨b,go,fr,out,paid⟩ := visit_path B t V i ctx ix (S i.val) h.2.1 h.2.2
    have cost := visit_debit B t V i ctx ix
    refine ⟨b,go,fr,⟨h.1.trans (fr.mono visit_sub),?_,?_⟩,?_⟩
    · simpa only [S,scanned_next] using out
    · simpa only [F,S,scanned_next] using paid
    · rw [next i]; omega
  let os := qset ratio 0 ++ [.const winner 0]
  let a := evalBlock os v
  have init := Physical.blockRun os v (by simp [os,qset,Named.Op.lower])
  have fr := evalBlock_frame (d := ({132,133,134} : Finset ℕ)) (m := v) (ops := os) (by
    simp [os,qset,ratio,winner,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have fa := fr.mono (show ({132,133,134} : Finset ℕ)⊆writes by decide)
  have sel : Selected ((0,0) : ℚ × Coeff d) a := by
    refine ⟨?_,0,?_,Or.inl ⟨rfl,rfl⟩⟩
    · constructor <;> simp [a,os,qset,ratio,winner,evalBlock,Named.Op.lower,bank,Finsupp.update_apply,Op.eval]
    · simp [a,os,qset,ratio,winner,evalBlock,Named.Op.lower,bank,Finsupp.update_apply,Op.eval]
  have src := input.keep fa
  have h : I 0 a := ⟨fa,sel,meter.keep fr (by decide) (by decide)⟩
  have total := Executed.times_charged F 8 allow (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) stable step a h src.listLen src.literals.1 src.literals.2.1
  obtain ⟨u,scan,_,_⟩ := times_path 136 137 count visit V.length I visitWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) stable (by
      intro i a h ix left one; obtain ⟨b,go,fr,h',_⟩ := step i a h ix left one; exact ⟨b,go,fr,h'⟩)
    a h src.listLen src.literals.1 src.literals.2.1
  change Executed.count (.seq (block os) (.seq (times 136 137 count visit) .skip)) v ≤ _
  rw [Executed.seq init (scan.seq (Physical.skip _)),Executed.seq scan (Physical.skip _),Executed.skip,
    Executed.block os v (by simp [os,qset,Named.Op.lower])]
  have zeroF : F 0=ops := rfl
  have endF : F V.length=ops+(C5.face B t V).work := by simp [F,S,scanned_full,Run.work,no_calls]
  rw [zeroF,endF] at total
  change 3+(_+0)≤_
  split
  · omega
  · rename_i ne; have len := List.length_pos_iff.mpr ne; omega

end Face
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
