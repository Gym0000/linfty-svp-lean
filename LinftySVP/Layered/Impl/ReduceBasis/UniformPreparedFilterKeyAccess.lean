import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterRecords
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeyRead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

theorem filterReadIn {p i zp T X : ℕ} (q : ℚ) (ph : 257<p) (endAt : Sort.atRecord p i+3≤T) (payload : zp≤T)
    (aw : T.size≤X) (qw : Rational.Width q X) :
    FragmentIn (seqs Filter.readParts) Filter.readRegs
      (fun m => Sort.Record m (Sort.atRecord p i) (q,(zp:ℤ)) ∧ m Sort.src.val=(p:ℤ) ∧ m 228=(i:ℤ) ∧ Literals m)
      (fun u => Rational.Pair u Filter.key.val q ∧ u Filter.vec.val=(zp:ℤ)) ⟨8,T,X⟩ := by
  apply runWithSpec (fun m h => Filter.key_read_path m q ph h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w fit m ⟨buf,src,ix,lit⟩
  let atKey := Sort.atRecord p i
  have high : 257<atKey := by dsimp [atKey,Sort.atRecord]; omega
  have cap : 257≤T := by omega
  obtain ⟨b,k,first,kf,mb,pos⟩ := recordAddressIn 221 Sort.src 228 p i T X (by decide) (by decide) cap (by omega)
    aw w fit m ⟨src,ix⟩
  have raw := buf.bank high mb (by decide)
  have lb := local_literals (mb.mono (by decide : ({48,(221:R).val}:Finset ℕ)⊆locals 222)) lit
  have get := readPairSafe Filter.key 221 atKey T X q high (by omega) (by decide) (by decide) aw qw
    w fit.1 fit.2 b pos lb.2.1 raw.value
  let c := evalBlock (qread Filter.key 221) b
  obtain ⟨bc,_⟩ := Sort.fetch_score Filter.key 221 b atKey q high (by decide) pos (by decide) (by decide) lb.2.1 raw.value
  have ptr : c 221=(atKey:ℤ) := (bc _ (by decide)).trans pos
  have twoC : c 46=2 := (bc _ (by decide)).trans lb.2.2
  have value : c (atKey+2)=(zp:ℤ) := (bc _ (by simp [Filter.key]; omega)).trans raw.ptr
  let os : Ops := [.add addr 221 two,.load Filter.vec addr]
  have rd (j : ℕ) (le : j≤T) : bits (j:ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (aw.trans fit.2)
  have safe : safeBlock w os c := by
    have room := fit.1
    change T≤w.hi at room
    have plus : bits ((atKey:ℤ)+2)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_ofNat] using rd (atKey+2) (by omega)
    simp [os,addr,two,Filter.vec,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,ptr,twoC,show ((atKey:ℤ)+2).toNat=atKey+2 by omega,show atKey+2≠48 by omega,value,
      show addressBits atKey≤_ from rd atKey (by omega),show bits (2:ℤ)≤_ from rd 2 (by omega),show addressBits zp≤_ from rd zp payload,plus] <;> omega
  refine ⟨_,_,first.seq ((Steps.block Filter.readKey (safeAppend _ os get safe)).seq (Steps.skip _ _)),?_⟩
  change k≤3 at kf
  change k+(5+0)≤8
  omega

theorem filterSaveIn {d bp zp T X : ℕ} (z : Coeff d) (vs : List (Coeff d)) (yes : Bool) (high : 257<bp-d)
    (room : d≤bp) (safe : zp+d≤bp-d) (endAt : bp≤T) (aw : T.size≤X) (zw : zwidth z≤X) (lenW : vs.length.size≤X) :
    FragmentIn (.ifPos Filter.keep Filter.save .skip) (Filter.saveRegs∪words (bp-d) d)
      (fun v => v Filter.keep.val=Layer.boolWord yes ∧ v Filter.accepted.val=(bp:ℤ) ∧ v Filter.number.val=(vs.length:ℤ) ∧
        v Filter.vec.val=(zp:ℤ) ∧ v rank.val=(d:ℤ) ∧ Literals v ∧ Packed v bp vs ∧ CoeffAt v zp z)
      (fun u => u Filter.accepted.val=(Filter.saveBase yes bp d:ℤ) ∧ u Filter.number.val=((Filter.savedList yes z vs).length:ℤ) ∧
        Packed u (Filter.saveBase yes bp d) (Filter.savedList yes z vs)) ⟨8+11*d,T,X⟩ := by
  apply runWithSpec (fun v h => Filter.save_path v z vs yes h.1 h.2.1 h.2.2.1 h.2.2.2.1 high room safe
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
  rintro w fit m ⟨on,ptr,count,src,dim,lit,_,data⟩
  have cap : 257≤T := by omega
  have top := cap.trans fit.1
  have rd (j : ℕ) (le : j≤T) : bits (j:ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (aw.trans fit.2)
  cases yes with
  | false =>
    have eq : m Filter.keep.val=0 := on
    exact ⟨_,3,Steps.ifFalse (eq ▸ (by decide : ¬0<(0:ℤ))) top (eq ▸ rd 0 (by omega)) (Steps.skip w m),by change 3≤8+11*d; omega⟩
  | true =>
    have eq : m Filter.keep.val=1 := on
    let e := m.update 209 (m 209-m 161)
    have pp : m 209=(bp:ℤ) := ptr
    have dd : m 161=(d:ℤ) := dim
    have opSafe : safeOp w m ((Named.Op.sub Filter.accepted Filter.accepted rank).lower bank 0) := by
      simp [Filter.accepted,rank,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,pp,dd,
        show addressBits bp≤_ from rd bp endAt,show addressBits d≤_ from rd d (by omega)] <;> omega
    have start : Steps w (op (.sub Filter.accepted Filter.accepted rank)) m e 1 := Steps.atom _ (by simp [Named.Op.lower]) opSafe
    have me : SameOutside {209} m e := (SameOutside.refl _ _).update (by decide : 209∈({209}:Finset ℕ)) _
    have base : e Filter.accepted.val=((bp-d:ℕ):ℤ) := by simp [e,Filter.accepted,Finsupp.update_apply,pp,dd,Int.ofNat_sub room]
    have le := local_literals (me.mono (by decide : ({209}:Finset ℕ)⊆locals 210)) lit
    obtain ⟨b,k,copy,fee,eb,_⟩ := copyIn Filter.accepted Filter.vec (bp-d) zp T X z high (by decide) (by decide)
      (Or.inr (Or.inl safe)) (Or.inr (by omega)) (by omega) aw (fun i => (SlideMemory.digit_le_width z i).trans zw)
      w fit e ⟨base,(me _ (by decide)).trans src,(me _ (by decide)).trans dim,le,data.keep (by decide : 256≤257) (me.mono (by decide))⟩
    have incSafe : safeOp w b ((inc Filter.number).lower bank 0) := by
      have oneB := (vector_literals high eb le).2.1
      have num : b 210=(vs.length:ℤ) := (outside_cursor high eb Filter.number (by decide)).trans ((me _ (by decide)).trans count)
      simp [inc,Filter.number,one,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,num,oneB,
        show addressBits vs.length≤_ from lenW.trans fit.2,show bits (1:ℤ)≤_ from rd 1 (by omega)] <;> omega
    have last := Steps.atom (inc Filter.number) (by simp [inc,Named.Op.lower]) incSafe
    refine ⟨_,_,Steps.ifTrue (eq ▸ (by decide : 0<(1:ℤ))) top (eq ▸ rd 1 (by omega))
      (start.seq (copy.seq (last.seq (Steps.skip _ _)))),?_⟩
    change k≤5+11*d at fee
    change 1+(1+(k+(1+0)))≤8+11*d
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
