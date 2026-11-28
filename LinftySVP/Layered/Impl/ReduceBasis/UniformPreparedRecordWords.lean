import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVSortRecords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

theorem recordAddressIn (dest base ix : R) (p j T X : ℕ) (bk : base.val≠48) (ik : ix.val≠48)
    (cap : 257≤T) (endAt : Sort.atRecord p j≤T) (aw : T.size≤X) :
    FragmentIn (Sort.record dest base ix) {48,dest.val} (fun u => u base.val=(p:ℤ) ∧ u ix.val=(j:ℤ))
      (fun u => u dest.val=(Sort.atRecord p j:ℤ)) ⟨3,T,X⟩ := by
  apply flatWithSpec _ (fun u h => Sort.address_path dest base ix u p j h.1 h.2 bk ik)
  rintro w top wide u ⟨baseV,idx⟩
  have rd (k : ℕ) (hk : k≤T) : bits (k:ℤ)≤(w.env 0).width := (Nat.size_le_size hk).trans (aw.trans wide)
  change p+3*j≤T at endAt
  have three : bits ((j:ℤ)+j+j) ≤ (w.env 0).width := by simpa only [Nat.cast_add] using rd (j+j+j) (by omega)
  have rg (q : R) := q.isLt.trans (cap.trans top)
  simp [Sort.record,addr,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,bk,ik,baseV,idx,rg dest,rg base,rg ix,show addressBits p≤_ from rd p (by omega),
    show addressBits j≤_ from rd j (by omega),(by simpa only [Nat.cast_add] using rd (j+j) (by omega)),three] <;> omega

theorem readPairSafe (dst ptr : R) (p T X : ℕ) (q : ℚ) (high : 257<p) (endAt : p+2≤T)
    (dh : 49<dst.val) (ne : ptr.val≠dst.val) (aw : T.size≤X) (qw : Rational.Width q X)
    (w : Window) (top : T≤w.hi) (wide : X≤(w.env 0).width) (v : Memory)
    (pv : v ptr.val=(p:ℤ)) (lit : v 45=1) (data : Rational.Pair v p q) :
    safeBlock w (qread dst ptr) v := by
  have rg (r : R) := r.isLt.trans (by omega : 256<w.hi)
  have bound (k : ℕ) (hk : k≤T) : bits (k:ℤ)≤(w.env 0).width := (Nat.size_le_size hk).trans (aw.trans wide)
  have p1 : ((p:ℤ)+1).toNat=p+1 := by omega
  have pw : bits ((p:ℤ)+1)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using bound (p+1) (by omega)
  simp [qread,addr,one,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    pv,lit,data.num,data.den,ne,show 45≠dst.val by omega,show p+1≠dst.val by omega,show p+1≠48 by omega,
    p1,rg dst,rg ptr,rg (dst+1),show addressBits p≤_ from bound p (by omega),show bits (1:ℤ)≤_ from bound 1 (by omega),
    qw.num.trans wide,show addressBits q.den≤_ from qw.den.trans wide,pw] <;> omega

theorem writePairSafe (ptr src : R) (p T X : ℕ) (q : ℚ) (high : 257<p) (endAt : p+2≤T)
    (sh : 49<src.val) (dn : (src+1).val=src.val+1) (aw : T.size≤X) (qw : Rational.Width q X)
    (w : Window) (top : T≤w.hi) (wide : X≤(w.env 0).width) (v : Memory)
    (pv : v ptr.val=(p:ℤ)) (lit : v 45=1) (data : Rational.Pair v src.val q) :
    safeBlock w (qwrite ptr src) v := by
  have rg (r : R) := r.isLt.trans (by omega : 256<w.hi)
  have bound (k : ℕ) (hk : k≤T) : bits (k:ℤ)≤(w.env 0).width := (Nat.size_le_size hk).trans (aw.trans wide)
  have pw : bits ((p:ℤ)+1)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using bound (p+1) (by omega)
  simp [qwrite,addr,one,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
    pv,lit,(by omega),dn,data.num,data.den,show ptr.val≠p by omega,show 45≠p by omega,show src.val+1≠48 by omega,
    show src.val+1≠p by omega,rg ptr,rg src,show addressBits p≤_ from bound p (by omega),
    show bits (1:ℤ)≤_ from bound 1 (by omega),qw.num.trans wide,show addressBits q.den≤_ from qw.den.trans wide,pw] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
