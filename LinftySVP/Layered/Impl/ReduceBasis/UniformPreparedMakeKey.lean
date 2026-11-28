import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterRecords
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterPrice
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterVectors
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

structure KeyInput {m d} (B : Mat m d) (z : Coeff d) (p s sp dp kp i j ops pk old : ℕ) (v : Memory) : Prop where
  matrix : BasisAt B p s v
  lit : Literals v
  width : v wb.val=(C5.width B:ℤ)
  coeff : CoeffAt v (sp+i*d) z
  source : v facets.val=(sp:ℤ)
  dest : v Filter.signed.val=(dp:ℤ)
  index : v 228=(i:ℤ)
  cursor : v 227=(j:ℤ)
  keys : v Sort.src.val=(kp:ℤ)
  bits : v Filter.bitsMax.val=(old:ℤ)
  paid : Ledger v ops pk

noncomputable def makeWords {m d} (B : Mat m d) (z : Coeff d) (minus : Bool) (j ops pk old : ℕ) :=
  let V := Filter.oriented minus z
  let L := width B+zwidth V
  max (max (zwidth z) (priceWords V (width B) ops pk))
    (max (originWords m d L) (recordWords (C5.score B 0 V) old j))

noncomputable def makeSteps {m d} (B : Mat m d) (z : Coeff d) (minus : Bool) (ops pk : ℕ) :=
  let V := Filter.oriented minus z
  let L := width B+zwidth V
  4+(SlideMeasure.cost d 7+(priceSteps V (width B) ops pk+(scoreTime m d L+(32+5*Filter.numBits (C5.score B 0 V)))))

theorem makeKeyIn {m d p s sp dp kp i j T X : ℕ} (B : Mat m d) (z : Coeff d) (minus : Bool) (ops pk old : ℕ)
    (left : sp+i*d+d≤dp+j*d) (high : 257<dp) (before : ∀ (i : Fin m) (k : Fin d),p+i.val*s+2*k.val+1<dp)
    (keys : dp+j*d+d≤kp) (top : Sort.atRecord kp j+3≤T) (hm : m≤T) (hd : d≤T) (hs : s≤T) (hi : i≤T) (hj : j≤T)
    (aw : T.size≤X) (num : makeWords B z minus j ops pk old≤X) :
    let V := Filter.oriented minus z
    let zp := dp+j*d
    let k := Sort.atRecord kp j
    let q := C5.score B 0 V
    FragmentIn (Filter.makeKey minus) (Filter.keyWrites zp d k) (KeyInput B z p s sp dp kp i j ops pk old)
      (fun u => CoeffAt u zp V ∧ Sort.Record u k (q,(zp:ℤ)) ∧ Ledger u (ops+arithmeticFee (width B+zwidth V)) (max pk (width B+zwidth V)) ∧
        u 227=((j+1:ℕ):ℤ) ∧ u 207=(max old (Filter.numBits q):ℕ)) ⟨makeSteps B z minus ops pk,T,X⟩ := by
  intro V zp k q
  apply runWithSpec (fun a h => Filter.make_path B z minus a h.matrix h.lit h.width h.coeff left high before keys h.source
    h.dest h.index h.cursor h.keys ops pk old h.paid h.bits)
  intro w fit a h
  let L := C5.width B+zwidth V
  change max (max (zwidth z) (priceWords V (C5.width B) ops pk)) (max (originWords m d L) (recordWords q old j))≤X at num
  have low : kp≤k := Nat.le_add_right ..
  have hzp : 257<zp := by dsimp [zp]; omega
  have cap : 257≤T := by change k+3≤T at top; change zp+d≤kp at keys; omega
  have kw : 257<kp := by change zp+d≤kp at keys; omega
  have zpEnd : zp+d≤T := by change zp+d≤kp at keys; change k+3≤T at top; omega
  have srcEnd : sp+i*d+d≤T := by change sp+i*d+d≤zp at left; omega
  have rd (u : ℕ) (hu : u≤T) : bits (u:ℤ)≤(w.env 0).width := (Nat.size_le_size hu).trans (aw.trans fit.2)
  let os : Ops := [.mul aux 227 rank,.add Filter.vec Filter.signed aux,.mul aux 228 rank,.add Filter.member facets aux]
  let b := evalBlock os a
  let rowRegs : Finset ℕ := {49,136,137}
  have ranked : a 161=(d:ℤ) := h.matrix.columns
  have src : a 166=(sp:ℤ) := h.source
  have dst : a 202=(dp:ℤ) := h.dest
  have safe : safeBlock w os a := by
    have room := cap.trans fit.1
    have prod1 : bits ((j:ℤ)*d)≤(w.env 0).width := by simpa only [Nat.cast_mul] using rd (j*d) (by dsimp [zp] at zpEnd; omega)
    have prod2 : bits ((i:ℤ)*d)≤(w.env 0).width := by simpa only [Nat.cast_mul] using rd (i*d) (by omega)
    simp [os,aux,rank,Filter.vec,Filter.signed,Filter.member,facets,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ranked,src,dst,h.index,h.cursor,prod1,prod2,
      show addressBits i≤_ from rd i hi,show addressBits j≤_ from rd j hj,show addressBits d≤_ from rd d hd,
      show addressBits sp≤_ from rd sp (by omega),show addressBits dp≤_ from rd dp (by dsimp [zp] at zpEnd; omega)] <;> omega
  have ab : SameOutside rowRegs a b := evalBlock_frame (by simp [rowRegs,os,aux,Filter.vec,Filter.member,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have args : b Filter.vec.val=(zp:ℤ) ∧ b Filter.member.val=((sp+i*d:ℕ):ℤ) := by
    simp [b,os,zp,aux,rank,Filter.vec,Filter.signed,Filter.member,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      ranked,src,dst,h.index,h.cursor]
  have lb := local_literals (ab.mono (by decide : rowRegs⊆locals 138)) h.lit
  have rb := h.coeff.keep (by decide : 256≤257) (ab.mono (by decide))
  have copy : ∃ c t, Steps w (Filter.copySign minus) b c t ∧ t≤SlideMeasure.cost d 7 ∧ SameOutside (vecTemps∪words zp d) b c ∧ CoeffAt c zp V := by
    cases minus with
    | false =>
      obtain ⟨c,t,path,fee,post⟩ := copyIn Filter.vec Filter.member zp (sp+i*d) T X z hzp (by decide) (by decide)
        (Or.inr (Or.inl left)) (Or.inr srcEnd) zpEnd aw (fun ix => (SlideMemory.digit_le_width z ix).trans (by omega))
        w fit b ⟨args.1,args.2,(ab _ (by decide)).trans h.matrix.columns,lb,rb⟩
      exact ⟨_,_,path,fee.trans (by change 5+11*d≤5+12*d; omega),post⟩
    | true =>
      exact negativeIn z hzp (ReadableDuring.left left) (Or.inr srcEnd) zpEnd aw (by omega) w fit b
        ⟨args.2,args.1,(ab _ (by decide)).trans h.matrix.columns,lb,rb⟩
  obtain ⟨c,t,sign,sFee,bc,word⟩ := copy
  let D := vecTemps ∪ rowRegs
  have ac : SameOutside (D∪words zp d) a c := (ab.mono ((by decide : rowRegs⊆D).trans Finset.subset_union_left)).trans
    (bc.mono (Finset.union_subset_union (by decide : vecTemps⊆D) (by rfl)))
  have reg (r : R) (f : r.val∉D) := ac r.val (by have := r.isLt; simp [words,f]; omega)
  have lc := vector_literals hzp bc lb
  have ptrC := (outside_cursor hzp bc Filter.vec (by decide)).trans args.1
  have mat := Height.keep_basis_below h.matrix before high ac (by decide) (by decide) (fun j h => (Nat.le_add_right ..).trans (Finset.mem_Ico.mp h).1)
  have cash := Ledger.mk ((reg ledger (by decide)).trans h.paid.1) ((reg peak (by decide)).trans h.paid.2)
  obtain ⟨e,ke,pay,pFee,ce,paid⟩ := pricedIn V (width B) ops pk zpEnd cap aw (by omega) w fit c
    ⟨word,ptrC,mat.columns,(reg wb (by decide)).trans h.width,lc,cash⟩
  have lay : ScoreRoom m d p s zp T := ⟨cap,hm,hd,hs,fun row col => by have := before row col; dsimp [zp] at zpEnd; omega,Or.inr zpEnd⟩
  obtain ⟨f,kf,score,fFee,ef,value⟩ := originIn B V p s zp T X L Filter.vec (by decide) lay aw (Nat.le_add_right ..)
    (Nat.le_add_left ..) (by omega) w fit e ⟨mat.keepBank ce (by decide) (by decide),word.keep (by decide : 256≤257) (ce.mono (by decide)),
      (ce _ (by decide)).trans ptrC,local_literals (ce.mono (by decide : priceRegs Filter.widthZ⊆locals 256)) lc⟩
  let G := priceRegs Filter.widthZ ∪ locals 110
  have cf : SameOutside G c f := (ce.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
  obtain ⟨u,ku,save,uFee,_⟩ := filterRecordIn kp j zp T X old q kw top (by omega) aw (by omega) w fit f
    ⟨(cf _ (by decide)).trans ((reg 227 (by decide)).trans h.cursor),(cf _ (by decide)).trans ((reg Sort.src (by decide)).trans h.keys),
      (cf _ (by decide)).trans ptrC,value,(cf _ (by decide)).trans ((reg Filter.bitsMax (by decide)).trans h.bits),
      local_literals (cf.mono (by decide : G⊆locals 256)) lc⟩
  have tail := appendSteps (xs := pricedCoefficient Filter.vec Filter.widthZ) (ys := scoreCode zero Filter.vec::Filter.recordParts) pay (score.seq save)
  refine ⟨_,_,(Steps.block os safe).seq (sign.seq tail),?_⟩
  change ke≤priceSteps V (C5.width B) ops pk at pFee
  change kf≤ scoreTime m d L at fFee
  change ku≤32+5*Filter.numBits q at uFee
  change 4+(t+(ke+(kf+ku)))≤4+(SlideMeasure.cost d 7+(priceSteps V (C5.width B) ops pk+(scoreTime m d L+(32+5*Filter.numBits q))))
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
