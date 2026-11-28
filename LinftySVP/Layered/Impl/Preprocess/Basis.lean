import LinftySVP.Layered.Impl.Preprocess.Layout
import LinftySVP.Layered.Impl.Gamma.Pivot

/-! Check the replacement-column coefficient using the actual C4 pivot digit. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit
open scoped Classical

private def headerBase : Ops :=
  [.const 9 1,.const 10 0,.const 12 2,.load 11 0,.add 15 0 9,.load 5 15]
private def headerOffset : Ops :=
  [.mul 13 5 5,.mul 13 13 12,.add 8 13 12,.add 14 8 12,.add 14 0 14]
private def headerPrime : Ops := [.load 6 14,.add 15 14 9]
def headers : Text := .seq (block headerBase) (.seq (block headerOffset) (block headerPrime))

def selectFlag : Text := .ifPos 6 (.atom (.emod 3 20 6)) (.atom (.const 3 0))

def checkBasis : Text := .seq headers (.seq Gamma.Pivot.scan selectFlag)

structure HeaderData (x : Call) (m : Memory) : Prop where
  dim : m 5 = x.a.n
  modulus : m 6 = x.g.p
  probeLen : m 8 = (x.matrixLen+1 : ℕ)
  one : m 9 = 1
  zero : m 10 = 0
  len : m 11 = x.request.payload.length
  two : m 12 = 2
  gamma : m 14 = x.gammaPtr
  digits : m 15 = (x.gammaPtr+1 : ℕ)

theorem headers_run (x : Call) {m : Memory} (p : PacketData x.w x.request.payload m)
    (pw : bits (x.g.p : ℤ) ≤ (x.w.env 0).width) :
    ∃ u, Steps x.w headers m u 13 ∧ SameOutside scanRegs m u ∧ HeaderData x u := by
  obtain ⟨b,_,g⟩ := x.payload_reads (read_packet p)
  have dim : m (x.w.ptr+1) = x.a.n := (read_cons.mp b).1
  have base := p.base
  have head := p.head
  have room := p.room
  have stop := x.spill_end
  have len := x.total_length
  let n := x.a.n
  let z := x.w.ptr
  have eq : x.gammaPtr = z+1+x.matrixLen+2 := rfl
  have dg : x.gammaPtr+1 ≤ x.w.hi := by
    unfold Call.spill Call.basisPtr at stop
    omega
  have hl : n*n ≤ 2*n*n := by nlinarith only
  have nn : n ≤ n*n := by simpa [pow_two] using (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  have lb : 2*n*n+1 = x.matrixLen := rfl
  have small (q : ℕ) (hq : q ≤ x.w.hi) : addressBits q ≤ (x.w.env 0).width := addrWord x.w hq
  have w0 : bits 0 ≤ (x.w.env 0).width := Nat.zero_le _
  have wb := small z (by omega)
  have wb1 := small (z+1) (by omega)
  have wl := small x.request.payload.length (by omega)
  have wn := small n (by omega)
  have ws := small (n*n) (by omega)
  have wt := small (2*n*n) (by omega)
  have wp := small (x.matrixLen+1) (by omega)
  have wg := small (x.matrixLen+3) (by omega)
  have wgp := small x.gammaPtr (by omega)
  have nq : (n : ℤ)*n*2 = ((2*n*n : ℕ) : ℤ) := by push_cast; ring
  have nSq : (n : ℤ)*n = ((n*n : ℕ) : ℤ) := (Int.natCast_mul ..).symm
  have dbl : ((n*n : ℕ) : ℤ)*2 = ((2*n*n : ℕ) : ℤ) := by push_cast; ring
  have wb8 : ((2*n*n : ℕ) : ℤ)+2 = ((x.matrixLen+1 : ℕ) : ℤ) := by omega
  have wb14 : ((x.matrixLen+1 : ℕ) : ℤ)+2 = ((x.matrixLen+3 : ℕ) : ℤ) := by omega
  have dcast : (x.gammaPtr : ℤ)+1 = ((x.gammaPtr+1 : ℕ) : ℤ) := by omega
  have addr : (z : ℤ)+((x.matrixLen+3 : ℕ) : ℤ) = (x.gammaPtr : ℤ) := by
    rw [← Nat.cast_add,eq]; congr 1; omega
  have hdim : m (z+1) = (n : ℤ) := dim
  have nz : 257 < z := x.w.above
  have w1' : bits 1 ≤ (x.w.env 0).width := small 1 (by omega)
  have w2' : bits 2 ≤ (x.w.env 0).width := small 2 (by omega)
  have f0 (i : ℕ) (h : i < 256) : x.w.ptr ≠ i := by omega
  have f1 (i : ℕ) (h : i < 256) : x.w.ptr+1 ≠ i := by omega
  have wb0 : addressBits x.w.ptr ≤ (x.w.env 0).width := wb
  have rbq : (x.w.ptr : ℤ)+1 = ((x.w.ptr+1 : ℕ) : ℤ) := (by omega)
  have wb1' : addressBits (x.w.ptr+1) ≤ (x.w.env 0).width := wb1
  have dimw : addressBits x.a.n ≤ (x.w.env 0).width := wn
  let s := evalBlock headerBase m
  have bs : safeBlock x.w headerBase m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,headerBase,safeBlock,safeOp,Named.Op.lower,bank,
      Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,base,head,rbq,dim,f0,f1,
      w0,w1',w2',wb0,wl,wb1',dimw] <;> omega
  have fs : SameOutside {5,9,10,11,12,15} m s :=
    evalBlock_frame (by simp [headerBase,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have sd : s 5 = n := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,s,headerBase,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,base,rbq,dim,f0,f1,n]
  have sl : s 11 = x.request.payload.length := by
    simp (disch := omega) [s,headerBase,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,head,f0]
  have so : s 9 = 1 := by simp [s,headerBase,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have sz : s 10 = 0 := by simp [s,headerBase,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have st : s 12 = 2 := by simp [s,headerBase,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have sb : s 0 = (z : ℤ) := (fs 0 (by decide)).trans base
  let t := evalBlock headerOffset s
  have ts : safeBlock x.w headerOffset s := by
    simp [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,headerOffset,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,sb,sd,st,nSq,dbl,wb8,wb14,addr,wb,wn,ws,wt,wp,wg,w2']
    <;> omega
  have ft : SameOutside {8,13,14} s t :=
    evalBlock_frame (by simp [headerOffset,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have tp : t 14 = x.gammaPtr := by
    simp [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,t,headerOffset,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sb,sd,st,nSq,dbl,wb8,wb14,addr]
  have tk : t 8 = (x.matrixLen+1 : ℕ) := by
    simp [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,t,headerOffset,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sd,st,nSq,dbl,wb8]
  have keep (i : ℕ) (hi : 257 < i) : t i = m i :=
    (ft i (by simp; omega)).trans (fs i (by simp; omega))
  have tg : t x.gammaPtr = (x.g.p : ℤ) := (keep _ (by omega)).trans (x.gamma_reads g).1
  have t9 := (ft 9 (by decide)).trans so
  have pw' : addressBits x.g.p ≤ (x.w.env 0).width := pw
  have last : safeBlock x.w headerPrime t := by
    simp [headerPrime,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,tp,t9,tg,wgp,pw',w1'] <;> omega
  let u := evalBlock headerPrime t
  have fu : SameOutside {6,15} t u :=
    evalBlock_frame (by simp [headerPrime,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have u6 : u 6 = x.g.p := by
    simp [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,u,headerPrime,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tp,tg]
  have u15 : u 15 = (x.gammaPtr+1 : ℕ) := by
    simp [-Nat.cast_add,-Int.natCast_add,-Nat.cast_mul,-Int.natCast_mul,u,headerPrime,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tp,t9,dcast]
  have fl : SameOutside scanRegs m u :=
    ((fs.mono (by decide)).trans (ft.mono (by decide))).trans (fu.mono (by decide))
  have out (i : ℕ) (h₁ : i ∉ ({6,15} : Finset ℕ)) (h₂ : i ∉ ({8,13,14} : Finset ℕ)) :
      u i = s i := (fu i h₁).trans (ft i h₂)
  refine ⟨u,(Steps.block _ bs).seq ((Steps.block _ ts).seq (Steps.block _ last)),fl,?_⟩
  exact ⟨(out _ (by decide) (by decide)).trans sd,u6,(fu 8 (by decide)).trans tk,
    (out _ (by decide) (by decide)).trans so,(out _ (by decide) (by decide)).trans sz,
    (out _ (by decide) (by decide)).trans sl,(out _ (by decide) (by decide)).trans st,
    (fu 14 (by decide)).trans tp,u15⟩

private theorem pivot_exists (x : Call) (hg : GammaAt x.a x.ell x.g) :
    ∃ j, pivot x.g.u = some j := by
  obtain ⟨p,hp,gen⟩ := hg
  have ppos : 0 < p := by
    have low := primeSearchLower_ge_two x.a.B x.ell
    have high := (primeLoop_range _ _ _ _ _ p hp).1
    omega
  obtain ⟨k,hk,hm⟩ := andThen_ok gen
  simp only [costed_value,PMF.mem_support_pure_iff,Except.ok.injEq] at hm
  let : NeZero p := ⟨ppos.ne'⟩
  let idx : Fin (p^x.a.n-1) := ⟨k,uniform_lt hk⟩
  have nz : (fun i : Fin x.a.n => digit p (k+1) i.val) ≠ 0 := by
    intro zero
    apply (Implementation.nonzeroVectorEquiv x.a.n p idx).property
    funext i
    rw [Implementation.NonzeroVectorRuntime.nonzeroVector_coordinate]
    change ((digit p (k+1) i.val : ℕ) : ZMod p) = 0
    rw [congrFun zero i]
    simp
  apply Gamma.Pivot.exists_pivot
  rw [hm]
  exact nz

private theorem digit_bound (x : Call) (hg : GammaAt x.a x.ell x.g) (i : Fin x.a.n) :
    x.g.u i < x.g.p := by
  obtain ⟨p,hp,gen⟩ := hg
  have pos := (primeSearchLower_ge_two x.a.B x.ell).trans (primeLoop_range _ _ _ _ _ p hp).1
  rw [gamma_prime_tag gen]
  exact gamma_digits (by omega) gen i

theorem checkBasis_run (x : Call) {r : Reduction} (avail : callable r x.request x.w)
    {m : Memory} (p : PacketData x.w x.request.payload m) (fits : x.Fits) :
    ∃ u k, Steps x.w checkBasis m u k ∧ k ≤ 7*x.a.n+22 ∧
      SameOutside scanRegs m u ∧ HeaderData x u ∧ 0 < u 3 ∧
      bits (u 3) ≤ (x.w.env 0).width := by
  have hg := avail.2.1.2
  have pw := x.words_width fits.2 (x.gamma_bound avail) (x.g.p : ℤ) (by simp [gammaWords])
  obtain ⟨t,start,stFrame,h⟩ := headers_run x p pw
  have gs := (x.gamma_reads (x.payload_reads (read_packet (packet_scan p stFrame))).2.2).2.1
  obtain ⟨j,hj⟩ := pivot_exists x hg
  have hc := x.spill_end
  have room := p.room
  have far : 256 < x.gammaPtr+1 := by have := x.w.above; unfold Call.gammaPtr Call.ellPtr; omega
  have size : x.gammaPtr+1+x.a.n ≤ x.w.hi := by
    change x.basisPtr ≤ x.w.hi
    unfold Call.spill at hc
    omega
  have table : Gamma.Pivot.Table t (x.gammaPtr+1) x.g.u := by
    refine ⟨h.zero,h.one,h.digits,?_⟩
    intro i
    have eq := gs i.val (by simpa using i.isLt)
    rw [List.getElem_ofFn] at eq
    exact eq.trans (congrArg (fun j => (x.g.u j : ℤ)) (Fin.ext rfl))
  obtain ⟨v,scan,vs,found⟩ := Gamma.Pivot.scan_run hj table far size (digit_bound x hg) pw
  have sub : Gamma.Pivot.scanWrites ⊆ scanRegs := by decide
  have mp := (vs 6 (by decide)).trans h.modulus
  have positive : 0 < v 6 := by rw [mp]; exact_mod_cast (show 0 < x.g.p by have := modulus_ge_two hg; omega)
  have xw : bits (x.g.u j : ℤ) ≤ (x.w.env 0).width :=
    (Nat.size_le_size (digit_bound x hg j).le).trans pw
  have pw' : addressBits x.g.p ≤ (x.w.env 0).width := pw
  have xw' : addressBits (x.g.u j) ≤ (x.w.env 0).width := xw
  have hbig : ctl < x.w.hi := by change 256 < x.w.hi; have := x.w.above; omega
  have safe : safeOp x.w v ((Named.Op.emod (3 : Reg) 20 6).lower bank 0) := by
    simp [Named.Op.lower,bank,Op.instruction,safeOp,memoryAddresses,operands,mp,found.digit,pw',xw']
    change 256 < x.w.hi at hbig
    omega
  let out := ((Named.Op.emod (3 : Reg) 20 6).lower bank 0).eval v false
  have val : out 3 = (x.g.u j : ℤ) := by
    have lt : (x.g.u j : ℤ) < x.g.p := by exact_mod_cast digit_bound x hg j
    simp [out,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,mp,found.digit,Int.emod_eq_of_lt (by positivity) lt]
  have tailFrame : SameOutside {3} v out := SameOutside.update_singleton _ _ _
  have allFrame := (stFrame.trans (vs.mono sub)).trans (tailFrame.mono (by decide : {3} ⊆ scanRegs))
  have keep (i : ℕ) (a : i ∉ Gamma.Pivot.scanWrites) (b : i ∉ ({3} : Finset ℕ)) :
      out i = t i := (tailFrame i b).trans (vs i a)
  have outHeader : HeaderData x out :=
    ⟨(keep 5 (by decide) (by decide)).trans h.dim,(keep 6 (by decide) (by decide)).trans h.modulus,
     (keep 8 (by decide) (by decide)).trans h.probeLen,(keep 9 (by decide) (by decide)).trans h.one,
     (keep 10 (by decide) (by decide)).trans h.zero,(keep 11 (by decide) (by decide)).trans h.len,
     (keep 12 (by decide) (by decide)).trans h.two,(keep 14 (by decide) (by decide)).trans h.gamma,
     (keep 15 (by decide) (by decide)).trans h.digits⟩
  have flag := Steps.ifTrue (r := (6 : Reg)) (b := .atom (.const 3 0))
    positive hbig (mp ▸ pw) (Steps.atom (.emod 3 20 6) (by intro d h; cases h) safe)
  have jn := j.isLt
  exact ⟨out,_,start.seq (scan.seq flag),by omega,allFrame,outHeader,
    val ▸ (by exact_mod_cast (Gamma.Pivot.first hj).1),val ▸ xw⟩

end LinftySVP.Layered.Main.Impl.Preprocess
