import LinftySVP.Layered.Impl.ReduceBasis.MVFilterRecordDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorTransformDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKey

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 12000

private theorem key_allowance (m d W : ℕ) (rows : m≤W) (dim : d≤W) (minimum : 3≤W) :
    4*(180+50*d+2*SlideMemory.vectorFee d W+scoreTime m d W+10*scoreWidth m d W) ≤ arithmeticFee W := by
  have grow : 180+50*d+2*SlideMemory.vectorFee d W+scoreTime m d W+10*scoreWidth m d W ≤
      180+50*W+2*SlideMemory.vectorFee W W+scoreTime W W W+10*scoreWidth W W W := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost,scoreTime,rowTime,rowOperandLimit,scoreOperandLimit,scoreWidth,residualWidth,rowWidth]; gcongr
  apply (Nat.mul_le_mul_left _ grow).trans
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le minimum
  dsimp only [SlideMemory.vectorFee,SlideMeasure.cost,scoreTime,rowTime,rowOperandLimit,scoreOperandLimit,
    scoreWidth,residualWidth,rowWidth,arithmeticFee]; ring_nf; omega

/-- Creating this exact occurrence also reserves its post-sort coefficient
measurement, a possible accepted-vector copy and its outer scan control. -/
theorem make_debit {m d p s sp dp kp i j : ℕ} (B : Mat m d) (z : Coeff d) (minus : Bool) (a : Memory)
    (hd : 0<d) (mat : BasisAt B p s a) (lit : Literals a) (wide : a wb.val=(width B : ℤ))
    (oldZ : CoeffAt a (sp+i*d) z) (left : sp+i*d+d≤dp+j*d) (high : 257<dp)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp)
    (keys : dp+j*d+d≤kp) (src : a facets.val=(sp : ℤ)) (dst : a signed.val=(dp : ℤ))
    (idx : a 228=(i : ℤ)) (cur : a 227=(j : ℤ)) (keyPtr : a Sort.src.val=(kp : ℤ))
    (ops pk bits : ℕ) (cash : Ledger a ops pk) (bitsA : a bitsMax.val=(bits : ℤ)) :
    let V := oriented minus z
    4*(64+15*d+SlideMemory.vectorFee d (zwidth V)+Executed.count (makeKey minus) a) ≤ arithmeticFee (width B+zwidth V) := by
  intro V
  let zp := dp+j*d
  let k := Sort.atRecord kp j
  let q := C5.score B 0 V
  have zh : 257<zp := by dsimp [zp]; omega
  have kh : 257<kp := by omega
  have endZ : zp+d≤k := by dsimp [k,Sort.atRecord,zp]; omega
  let os : Ops := [.mul aux 227 rank,.add vec signed aux,.mul aux 228 rank,.add member facets aux]
  let b := evalBlock os a
  let T : Finset ℕ := {49,136,137}
  have setup := Physical.blockRun os a (by simp [os,Named.Op.lower])
  have ab := evalBlock_frame (ops := os) (m := a) (d := T) (by simp [os,T,vec,member,aux,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have dim : a 161=(d : ℤ) := mat.columns
  have sv : a 166=(sp : ℤ) := src
  have dv : a 202=(dp : ℤ) := dst
  have args : b vec.val=(zp : ℤ) ∧ b member.val=((sp+i*d : ℕ) : ℤ) := by
    simp [b,os,zp,vec,member,aux,signed,facets,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,idx,cur,dim,sv,dv]
  have lb := local_literals (ab.mono (by decide : T⊆locals 138)) lit
  have rb := oldZ.keep (by decide : 256≤257) (ab.mono (by decide))
  have copy : ∃ c, Physical (copySign minus) b c ∧ SameOutside (vecTemps∪words zp d) b c ∧ CoeffAt c zp V := by
    cases minus
    · exact copyZ_path vec member zp (sp+i*d) z b zh (by decide) (by decide) args.1 args.2 ((ab _ (by decide)).trans dim) lb rb (ReadableDuring.left left)
    · exact negative_path z zh args.2 args.1 ((ab _ (by decide)).trans dim) lb rb (ReadableDuring.left left)
  obtain ⟨c,sign,bc,word⟩ := copy
  let X := vecTemps∪T
  have ac : SameOutside (X∪words zp d) a c := (ab.mono ((show T⊆X by decide).trans Finset.subset_union_left)).trans
    (bc.mono (Finset.union_subset_union (by decide : vecTemps⊆X) (by rfl)))
  have reg (r : R) (f : r.val∉X) := ac r.val (by have := r.isLt; simp [words,f]; omega)
  have lc := vector_literals zh bc lb
  have ptrC := (outside_cursor zh bc vec (by decide)).trans args.1
  have mc := Height.keep_basis_below mat before high ac (by decide) (by decide) (fun j h => (Nat.le_add_right ..).trans (Finset.mem_Ico.mp h).1)
  have cashC := Ledger.mk ((reg ledger (by decide)).trans cash.1) ((reg peak (by decide)).trans cash.2)
  obtain ⟨e,pay,ce,paid⟩ := coefficient_fee V vec widthZ c zp (width B) ops pk (by decide) (by decide) (by decide) (by decide) (by decide)
    word ptrC mc.columns ((reg wb (by decide)).trans wide) lc cashC (by decide) (by decide)
  have le := local_literals (ce.mono (by decide : priceRegs widthZ⊆locals 256)) lc
  obtain ⟨f,score,ef,value⟩ := origin_score_path B V vec (mc.keepBank ce (by decide) (by decide))
    (word.keep (by decide : 256≤257) (ce.mono (by decide))) ((ce _ (by decide)).trans ptrC) le (by decide)
  let G := priceRegs widthZ∪locals 110
  have cf : SameOutside G c f := (ce.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
  obtain ⟨u,save,fu,record,next,bitsU⟩ := record_path f q kh ((cf _ (by decide)).trans ((reg 227 (by decide)).trans cur))
    ((cf _ (by decide)).trans ((reg Sort.src (by decide)).trans keyPtr)) ((cf _ (by decide)).trans ptrC) value bits
    ((cf _ (by decide)).trans ((reg bitsMax (by decide)).trans bitsA)) (local_literals (cf.mono (by decide : G⊆locals 256)) lc)
  let K := C5.width B+zwidth V
  have wbK : C5.width B≤K := Nat.le_add_right ..
  have wzK : zwidth V≤K := Nat.le_add_left ..
  have cp : Executed.count (copySign minus) b ≤ 5+12*d := by
    cases minus with
    | false =>
      have c := copyZ_count vec member zp (sp+i*d) b zh (oldZ.imp And.left And.left) (by decide) (by decide)
        args.1 args.2 ((ab _ (by decide)).trans dim) lb
      change Executed.count (copyZ vec member) b ≤ _; omega
    | true => exact negative_count zh args.1 ((ab _ (by decide)).trans dim) lb
  have pc := priced_coefficient_count V vec widthZ c zp (by decide) (by decide) (by decide) (by decide) word ptrC mc.columns lc
  have sc := origin_count B V vec (mc.keepBank ce (by decide) (by decide)) (word.keep (by decide : 256≤257) (ce.mono (by decide)))
    ((ce _ (by decide)).trans ptrC) le (by decide) K wbK wzK
  have rc := record_count f q kh ((cf _ (by decide)).trans ((reg 227 (by decide)).trans cur))
    ((cf _ (by decide)).trans ((reg Sort.src (by decide)).trans keyPtr)) ((cf _ (by decide)).trans ptrC) value bits
    ((cf _ (by decide)).trans ((reg bitsMax (by decide)).trans bitsA)) (local_literals (cf.mono (by decide : G⊆locals 256)) lc)
  have widthQ : Rational.Width q (scoreWidth m d K) := origin_score_width B V K wbK wzK
  have nb : numBits q ≤ 2*scoreWidth m d K := by
    obtain ⟨n,s⟩ := widthQ; change q.num.natAbs.size≤_ at n; change q.den.size≤_ at s; unfold numBits; omega
  let finish := score.seq save
  let both := Physical.append (xs := pricedCoefficient vec widthZ) (ys := scoreCode zero vec::recordParts) pay finish
  have actual : Executed.count (makeKey minus) a ≤ 53+12*d+SlideMemory.vectorFee d (zwidth V)+scoreTime m d K+10*scoreWidth m d K := by
    change Executed.count (.seq (block os) (.seq (copySign minus) (seqs (pricedCoefficient vec widthZ++(scoreCode zero vec::recordParts))))) a ≤ _
    rw [Executed.seq setup (sign.seq both),Executed.seq sign both,Executed.block _ a (by simp [os,Named.Op.lower]),
      Executed.append_count (xs := pricedCoefficient vec widthZ) (ys := scoreCode zero vec::recordParts) pay finish]
    change 4+(_+(_+Executed.count (.seq (scoreCode zero vec) (seqs recordParts)) e)) ≤ _
    rw [Executed.seq score save]; omega
  have vf : SlideMemory.vectorFee d (zwidth V) ≤ SlideMemory.vectorFee d K := by dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr
  have allow := key_allowance m d K (by unfold C5.width at wbK; omega) (by unfold C5.width at wbK; omega)
    (by dsimp [K,C5.width,zwidth]; omega)
  change 4*(_+Executed.count (makeKey minus) a)≤arithmeticFee K
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
