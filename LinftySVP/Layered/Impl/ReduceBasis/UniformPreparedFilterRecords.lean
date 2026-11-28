import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRecordWords
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBitLength
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterRecordDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

theorem safeAppend {w m} (xs ys : Ops) (a : safeBlock w xs m) (b : safeBlock w ys (evalBlock xs m)) :
    safeBlock w (xs++ys) m := by
  induction xs generalizing m with
  | nil => exact b
  | cons op os ih => exact ⟨a.1,a.2.1,ih a.2.2 b⟩

private def bumpTail := seqs [op (.add 140 140 141),ifLT Filter.bitsMax 140 (op (mov Filter.bitsMax 140)) .skip,op (inc 227)]
private def bumpArgs (q : ℚ) (old i : ℕ) : List (ℕ × ℤ) :=
  [(44,0),(45,1),(140,q.num.natAbs.size),(141,q.den.size),(207,old),(227,i)]
noncomputable def recordWords (q : ℚ) (old i : ℕ) :=
  max (max 2 (UniformPreparedScore.wq q)) (scalarTrace bumpTail (registerImage (bumpArgs q old i))).2.width

private theorem bumpRun {w : Window} (m : Memory) (q : ℚ) (i old X : ℕ)
    (pair : Rational.Pair m 108 q) (index : m 227=(i:ℤ)) (maxV : m Filter.bitsMax.val=(old:ℤ)) (lit : Literals m)
    (prices : recordWords q old i≤X) (top : 257≤w.hi) (wide : X≤(w.env 0).width) :
    ∃ b k, Steps w (seqs Filter.bumpParts) m b k := by
  let args := bumpArgs q old i
  change max (max 2 (bits q.num+bits (q.den:ℤ))) (scalarTrace bumpTail (registerImage args)).2.width≤X at prices
  obtain ⟨a,k,num,_,ma,nd⟩ := bitLengthIn metric 140 q.num w ⟨top,(by omega : max 2 (bits q.num)≤X).trans wide⟩
    m ⟨lit,pair.num⟩
  have la := local_literals (ma.mono (by decide : insert 140 integerScratch ⊆ locals 142)) lit
  obtain ⟨b,l,den,_,ab,dd⟩ := bitLengthIn (metric+1) 141 (q.den:ℤ) w ⟨top,(by omega : max 2 (bits (q.den:ℤ))≤X).trans wide⟩
    a ⟨la,(ma _ (by decide)).trans pair.den⟩
  have lb := local_literals (ab.mono (by decide : insert 141 integerScratch ⊆ locals 142)) la
  have data : ∀ rz ∈ args, b rz.1=rz.2 := by
    intro rz hit
    simp only [args,bumpArgs,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [lb.1,lb.2.1,(ab 140 (by decide)).trans nd,dd,(ab 207 (by decide)).trans ((ma 207 (by decide)).trans maxV),
      (ab 227 (by decide)).trans ((ma 227 (by decide)).trans index)]
  have ok : (UniformVEnum.Scalar.check bumpTail (registerKeys args)).isSome=true := by
    change (UniformVEnum.Scalar.check bumpTail {44,45,140,141,207,227}).isSome=true; decide
  obtain ⟨v,j,tail⟩ := scalar_run bumpTail _ b _ ok (agreeImage args data) w top
    ((by omega : (scalarTrace bumpTail (registerImage args)).2.width≤X).trans wide)
  exact ⟨_,_,num.seq (den.seq tail)⟩

theorem storeKeySafe {p zp T X : ℕ} {w : Window} {v : Memory} (q : ℚ) (high : 257<p)
    (keyEnd : p+3≤T) (payload : zp≤T) (addrW : T.size≤X) (qw : Rational.Width q X)
    (top : T≤w.hi) (wide : X≤(w.env 0).width) (key : v 221=(p:ℤ)) (value : v Filter.vec.val=(zp:ℤ))
    (pair : Rational.Pair v 108 q) (lit : Literals v) : safeBlock w Filter.storeKey v := by
  let b := evalBlock (qwrite 221 metric) v
  have first := writePairSafe 221 metric p T X q high (by omega) (by decide) (by decide) addrW qw w top wide v key lit.2.1 pair
  apply safeAppend _ _ first
  obtain ⟨fr,_⟩ := Sort.save_score 221 metric v p q high (by decide) key (by decide) lit.2.1 pair
  have ptr : b 221=(p:ℤ) := (fr _ (by simp; omega)).trans key
  have payloadB : b 136=(zp:ℤ) := (fr _ (by simp; omega)).trans value
  have twoB : b 46=2 := (fr _ (by simp; omega)).trans lit.2.2
  have rd (j : ℕ) (hj : j≤T) : bits (j:ℤ)≤(w.env 0).width := (Nat.size_le_size hj).trans (addrW.trans wide)
  have plus : bits ((p:ℤ)+2)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_ofNat] using rd (p+2) (by omega)
  change safeBlock w [.add addr 221 two,.store addr Filter.vec] b
  simp [Filter.vec,addr,two,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    ptr,payloadB,twoB,show ((p:ℤ)+2).toNat=p+2 by omega,show addressBits p≤_ from rd p (by omega),
    show bits (2:ℤ)≤_ from rd 2 (by omega),show addressBits zp≤_ from rd zp payload,plus] <;> omega

theorem filterRecordIn (base i zp T X old : ℕ) (q : ℚ) (hi : 257<base) (endAt : Sort.atRecord base i+3≤T)
    (payload : zp≤T) (addrW : T.size≤X) (prices : recordWords q old i≤X) :
    let put := Sort.atRecord base i
    FragmentIn (seqs Filter.recordParts) (Filter.recordRegs∪words put 3)
      (fun m => m 227=(i:ℤ) ∧ m Sort.src.val=(base:ℤ) ∧ m Filter.vec.val=(zp:ℤ) ∧ Rational.Pair m 108 q ∧
        m Filter.bitsMax.val=(old:ℤ) ∧ Literals m)
      (fun u => Sort.Record u put (q,(zp:ℤ)) ∧ u 227=((i+1:ℕ):ℤ) ∧ u 207=(max old (Filter.numBits q):ℕ))
      ⟨32+5*Filter.numBits q,T,X⟩ := by
  intro put
  apply runWithSpec (fun m h => Filter.record_path m q hi h.1 h.2.1 h.2.2.1 h.2.2.2.1 old h.2.2.2.2.1 h.2.2.2.2.2)
  rintro w fit m ⟨idx,src,vec,pair,prev,lit⟩
  have hp : 257<put := by dsimp [put,Sort.atRecord]; omega
  have cap : 257≤T := by change put+3≤T at endAt; omega
  obtain ⟨b,k,pos,_,mb,slot⟩ := recordAddressIn 221 Sort.src 227 base i T X (by decide) (by decide) cap
    (by omega) addrW w fit m ⟨src,idx⟩
  have packed : Rational.Width q X := UniformPreparedScore.width_of _ ((le_max_right ..).trans ((le_max_left ..).trans prices))
  have lb := local_literals (mb.mono (by decide : ({48,(221:R).val}:Finset ℕ)⊆locals 222)) lit
  have vz := (mb _ (by decide)).trans vec
  have bv := keepPair mb (by decide) (by decide) pair
  have safe := storeKeySafe q hp endAt payload addrW packed fit.1 fit.2 slot vz bv lb
  let e := evalBlock Filter.storeKey b
  have store := Steps.block Filter.storeKey safe
  obtain ⟨e',ref,be,_⟩ := Filter.store_path b q hp slot vz bv lb
  obtain rfl : e=e' := ref.memory store
  let W := ({48,221}:Finset ℕ)∪words put 3
  have me : SameOutside W m e := (mb.mono ((show ({48,(221:R).val}:Finset ℕ)⊆{48,221} by decide).trans Finset.subset_union_left)).trans
    (be.mono (Finset.union_subset_union (by decide) (by rfl)))
  have keep (r : R) (free : r.val∉({48,221}:Finset ℕ)) := me r.val (Finset.notMem_union.mpr ⟨free,fun hit => by
    have lo := (Finset.mem_Ico.mp hit).1; have := r.isLt; omega⟩)
  have eq : Rational.Pair e 108 q := ⟨(keep 108 (by decide)).trans pair.num,(keep 109 (by decide)).trans pair.den⟩
  obtain ⟨u,j,last⟩ := bumpRun e q i old X eq ((keep 227 (by decide)).trans idx) ((keep Filter.bitsMax (by decide)).trans prev)
    ⟨(keep 44 (by decide)).trans lit.1,(keep 45 (by decide)).trans lit.2.1,(keep 46 (by decide)).trans lit.2.2⟩ prices (cap.trans fit.1) fit.2
  have path : Steps w (seqs Filter.recordParts) m u _ := pos.seq (store.seq last)
  exact ⟨_,_,path,(Executed.of_steps path) ▸ Filter.record_count m q hi idx src vec pair old prev lit⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
