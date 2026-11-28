import LinftySVP.Layered.Impl.ReduceBasis.MVScoreCostV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallMeterDebit
import LinftySVP.Layered.Impl.ReduceBasis.MVActualDenseScansV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

theorem score_vector_half {m d W} (z : Coeff d) (mr : m≤W) (dr : d≤W) (zw : zwidth z≤W) (floor : 3≤W) :
    2*(40+scoreTime m d W+SlideMemory.vectorFee d (zwidth z)) ≤ arithmeticFee W := by
  let X := W+2
  have x : 2 ≤ X := by dsimp [X]; omega
  have score := score_quarter m d W mr dr floor
  have vector := SlideMemory.meter_polynomial (.vector 0 0 0 z)
  change (3+(3+(3+(SlideMemory.vectorFee d (zwidth z)+(3+0)))))+10 ≤ 100*(zwidth z+2)^3 at vector
  have scale := vector.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right zw 2) 3))
  have room : 600*X^3 ≤ arithmeticFee W := by
    calc _ ≤ (64*X^5)*X^3 := Nat.mul_le_mul_right _ (by have h := Nat.pow_le_pow_left x 5; norm_num at h; omega)
         _ = _ := by change _=64*X^8; ring
  have nonzero := Nat.one_le_pow 3 X (by omega)
  change _ ≤ 100*X^3 at scale
  omega

namespace Pop
set_option maxRecDepth 12000

/-- The tag addressing, pending score, width, fee and strict winner update
consume at most half this occurrence's frozen arithmetic fee. -/
theorem pending_paid {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (i slot : ℕ) {p s tp a}
    (input : Prices B t p s tp a) (high : 257<slot) (cell : a 150=(slot : ℤ))
    (ix : a 148=(i : ℤ)) (vec : CoeffAt a (slot+1) z) (r : Run (Best d))
    (old : Selected a r.out) (meter : Ledger a r.localOps r.peak) :
    2*(6+Executed.count pending a) ≤ arithmeticFee (width B+pwidth t+zwidth z) := by
  let set : I := .add 151 150 one
  let b := (set.lower bank 0).eval a false
  have start := Physical.instruction set a (by simp [set,Named.Op.lower])
  have ab : SameOutside {151} a b := (SameOutside.refl _ _).update (by decide : 151∈({151} : Finset ℕ)) _
  have ptr : b 151=((slot+1 : ℕ) : ℤ) := by simp [b,set,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cell,input.literals.2.1]
  have bsrc := input.keep ab (by decide) (by decide)
  have mat : MetricInput B t z target 151 p s tp (slot+1) b :=
    ⟨bsrc.matrix,bsrc.point,vec.keep (by decide : 256≤257) (ab.mono (by decide)),bsrc.ptr,ptr,bsrc.literals⟩
  obtain ⟨c,score,bc,val⟩ := score_path B t z target 151 mat (by decide) (by decide)
  have ctx := bsrc.keep bc (by decide) (by decide)
  have vC := (mat.vector.keep (by decide : 110≤257) bc)
  obtain ⟨e,width,ce,zw⟩ := coeffWidth_path 151 139 (slot+1) z c (by decide) (by decide)
    (by decide) (by decide) ctx.literals ctx.matrix.columns ((bc _ (by decide)).trans ptr) vC
  let os : Ops := [.add widthArg wb wt,.add widthArg widthArg 139]
  let f := evalBlock os e
  have weight := Physical.blockRun os e (by simp [os,Named.Op.lower])
  have ef := evalBlock_frame (d := ({154} : Finset ℕ)) (ops := os) (m := e) (by
    simp [os,widthArg,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have ctxE := ctx.keep ce (by decide) (by decide)
  have wB : e 152=(C5.width B : ℤ) := ctxE.basisWidth
  have wT : e 153=(pwidth t : ℤ) := ctxE.pointWidth
  change e 139=(zwidth z : ℤ) at zw
  let n := C5.width B+pwidth t+zwidth z
  have arg : f widthArg.val=(n : ℤ) := by
    simp [f,os,widthArg,wb,wt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wB,wT,zw,n]
  let early : Finset ℕ := locals 110 ∪ {139,151,154}
  have af : SameOutside early a f := (((ab.mono (by decide)).trans (bc.mono (by decide))).trans
    (ce.mono (by decide))).trans (ef.mono (by decide))
  obtain ⟨g,bill,fg,billed⟩ := charge_path f n r.localOps r.peak arg (meter.keep af (by decide) (by decide))
    ((ctxE.keep ef (by decide) (by decide)).literals)
  let D := early ∪ billWrites
  have ag : SameOutside D a g := (af.mono Finset.subset_union_left).trans (fg.mono Finset.subset_union_right)
  have current := selected_keep old ag (by decide) (by decide) (by decide) (by decide) (by decide)
  have scoreG := keepPair fg (by decide) (by decide) (keepPair ef (by decide) (by decide) (keepPair ce (by decide) (by decide) val))
  have zp := (fg 151 (by decide)).trans ((ef 151 (by decide)).trans ((ce 151 (by decide)).trans ((bc 151 (by decide)).trans ptr)))
  obtain ⟨h,select,gh,ans⟩ := select_path g r.out current (by omega : 257<slot+1) ((ag _ (by decide)).trans ix) zp
    scoreG (vec.keep (by decide : 256≤257) (ag.mono (by decide))) (local_literals (ag.mono (by decide : D⊆locals 256)) input.literals)
  let W := C5.width B+pwidth t+zwidth z
  have wb : C5.width B≤W := by dsimp [W]; omega
  have wz : zwidth z≤W := by dsimp [W]; omega
  have scoreCost := score_count B t z target 151 mat (Or.inl (by decide)) (by decide) W wb wz
    (fun i => point_word t i (by (dsimp [W]; omega)))
  have widthCost := coeffWidth_count 151 139 (slot+1) z c (by decide) (by decide) (by decide) (by decide)
    ctx.literals ctx.matrix.columns ((bc _ (by decide)).trans ptr) vC
  have feeCost := Executed.straight_bound bill (k := 11) (by rfl)
  have chooseCost := Executed.straight_bound select (k := 9) (by rfl)
  have finish := select.seq (Physical.skip _)
  have tail := bill.seq finish
  have mid := weight.seq tail
  have go := width.seq mid
  change Executed.count (scoreCode target 151) b ≤ _ at scoreCost
  change Physical (op set) a b at start
  change Physical (block os) e f at weight
  have count : Executed.count pending a ≤ 23+scoreTime m d W+SlideMemory.vectorFee d (zwidth z) := by
    change Executed.count (.seq (op set) (.seq (scoreCode target 151) (.seq (coeffWidth 151 139) (.seq (block os) (.seq charge (.seq selectCode .skip)))))) a ≤ _
    rw [Executed.seq start (score.seq go),Executed.seq score go,Executed.seq width mid,Executed.seq weight tail,
      Executed.seq bill finish,Executed.seq select (Physical.skip _),Executed.skip,Executed.atom _ a (by simp [set,Named.Op.lower]),
      Executed.block os e (by simp [os,Named.Op.lower])]
    change 1+(_+(_+(2+(_+(_+0))))) ≤ _
    omega
  have funds := score_vector_half (m := m) (W := W) z (by unfold C5.width at wb; omega)
    (by unfold C5.width at wb; omega) wz (by dsimp [W,C5.width,pwidth,zwidth]; omega)
  change _ ≤ arithmeticFee W
  omega

end Pop
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
