import LinftySVP.Layered.Impl.Merge.TariffAmount
import LinftySVP.Layered.Impl.Merge.GCD

/-! Compute the reduced Bernoulli fraction and use the bit length of its
positive denominator minus one for the exact bounded sampler. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Tariff
open Algorithm Structured Kit Model Constructors.Expressions

def numerator (n : ℕ) := 40^n
def denominator (n : ℕ) := 19^n*N n
def divisor (n : ℕ) := (numerator n).gcd (denominator n)

theorem reduced (n : ℕ) : (q n).num.natAbs = numerator n/divisor n ∧ (q n).den = denominator n/divisor n := by
  have pos : denominator n ≠ 0 := (q_denominator_pos n).ne'
  have req : q n = Rat.normalize (numerator n : ℤ) (denominator n) pos := by
    rw [Rat.normalize_eq_mkRat,Rat.mkRat_eq_div,q_integer_representation]
    simp [numerator,denominator]
  rw [req,Rat.num_normalize,Rat.den_normalize]
  simp [divisor,← Int.natCast_ediv]

theorem den_size (a : Input) : (denominator a.n).size ≤ Scalar.base a := by
  have b := Nat.size_le_size (q_denominator_bound a.n)
  rw [Nat.size_pow] at b
  have height := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
  have threshold : Implementation.ClosureThreshold.width a.n a.S ≤ payloadBits a := by
    unfold payloadBits bootstrapBits; omega
  change (19^a.n*N a.n).size ≤ _
  unfold Scalar.base; omega

def divideOps : Ops := [.ediv 48 48 94,.ediv 49 49 94,.sub 94 49 13,.const 50 0]
def second : List Text := [Machine.power 48 92 40,Machine.power 49 93 40,
  block [.mul 49 49 90],Machine.gcd 94 48 49,block divideOps,Machine.addBits 50 94]
def coinWrites : Finset ℕ := {48,49,50,94,209,210,211,212,215,216,ctl}

private theorem divide_run {w : Window} (a : Input) (m : Memory) (rn : m 48 = (numerator a.n : ℤ))
    (rd : m 49 = (denominator a.n : ℤ)) (g : m 94 = (divisor a.n : ℤ)) (one : m 13 = 1)
    (nx : (numerator a.n).size ≤ Scalar.base a) (room : 256 < w.hi) (width : 2^4*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock divideOps m
    Steps w (block divideOps) m u 4 ∧ SameOutside ({48,49,50,94}:Finset ℕ) m u ∧
      u 48 = ((q a.n).num.natAbs : ℤ) ∧ u 49 = ((q a.n).den : ℤ) ∧
      u 94 = ((q a.n).den-1 : ℕ) ∧ u 50 = 0 := by
  have safe : safeBlock w divideOps m := by
    apply Scalar.safe divideOps m (Scalar.base a) (by simp [divideOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [divideOps,Scalar.literals,Scalar.loweredOps,Named.Op.lower,show bits (0:ℤ)=0 from rfl])
      _ room (Scalar.positive a) width
    intro i hi; rw [show Scalar.reads divideOps = {48,49,94,13} by decide] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact rn ▸ nx
    · exact rd ▸ den_size a
    · exact g ▸ (Nat.size_le_size (Nat.gcd_le_right _ (q_denominator_pos _))).trans (den_size a)
    · exact one ▸ Scalar.positive a
  obtain ⟨n,d⟩ := reduced a.n
  have pred : (↑((q a.n).den-1):ℤ) = ((q a.n).den:ℤ)-1 := by have := (q a.n).den_pos; omega
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [divideOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  rw [pred,n,d]
  simp [divideOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rn,rd,g,one]

structure Coin (a : Input) (m : Memory) : Prop where
  num : m 48 = ((q a.n).num.natAbs : ℤ)
  den : m 49 = ((q a.n).den : ℤ)
  bits : m 50 = (Nat.clog 2 (q a.n).den : ℕ)

theorem coins {w : Window} (a : Input) (m : Memory) {lev xs} (sz : sized w a lev xs) (room : 256 < w.hi)
    (dimRoom : a.n ≤ w.hi) (dim : m 40 = a.n) (intensity : m 90 = (N a.n : ℕ))
    (forty : m 92 = 40) (nineteen : m 93 = 19) (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) :
    ∃ z k, Steps w (Machine.chain second) m z k ∧ k ≤ 10*a.n+17*(denominator a.n).size+33 ∧
      SameOutside coinWrites m z ∧ Coin a z := by
  let n := a.n
  have width : Scalar.base a ≤ (w.env 0).width := by simpa using Scalar.room a sz (n := 0) (by decide)
  have pieces (b : ℕ) (small : b ≤ 40) (i : ℕ) (le : i ≤ n) : (b^i).size ≤ Scalar.base a := by
    have bv : addressBits b ≤ 6 := (Nat.size_le_size small).trans (by decide : (40:ℕ).size ≤ 6)
    have pow := Implementation.addressBits_pow_le b i
    have mul := Nat.mul_le_mul le bv
    change addressBits (b^i) ≤ _
    dsimp [n] at *; unfold Scalar.base; omega
  obtain ⟨u,first,f,up⟩ := Powers.dynamic (w := w) 48 92 40 40 n (by decide) (by decide) forty dim zero one room dimRoom
    (fun i hi => (pieces 40 le_rfl i hi).trans width) (Rank.address_word w (by omega : 40 ≤ w.hi))
  obtain ⟨v,secondPow,g,vp⟩ := Powers.dynamic (w := w) 49 93 40 19 n (by decide) (by decide)
    ((f 93 (by decide)).trans nineteen) ((f 40 (by decide)).trans dim) ((f 12 (by decide)).trans zero)
    ((f 13 (by decide)).trans one) room dimRoom (fun i hi => (pieces 19 (by decide) i hi).trans width)
    (Rank.address_word w (by omega : 19 ≤ w.hi))
  have before : SameOutside coinWrites m v := (f.mono (by decide)).trans (g.mono (by decide))
  have ni := (before 90 (by decide)).trans intensity
  have wi : addressBits (N a.n) ≤ (w.env 0).width := (Implementation.ClosureThreshold.N_width a.n a.S).trans
    (by have := Scalar.threshold a; omega)
  have w19 : bits ((19:ℤ)^n) ≤ (w.env 0).width := by
    rw [← Nat.cast_ofNat (R := ℤ) (n := 19),← Nat.cast_pow]; exact (pieces 19 (by decide) n le_rfl).trans width
  change v 49 = (↑(19^a.n:ℕ) : ℤ) at vp
  have vp' : v 49 = ((19:ℤ)^a.n) := by rw [Nat.cast_pow] at vp; exact vp
  have w19' : bits ((19:ℤ)^a.n) ≤ (w.env 0).width := w19
  let ops : Ops := [.mul 49 49 90]
  let t := evalBlock ops v
  have safe : safeBlock w ops v := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,vp',ni,w19',wi]; omega
  have keep : SameOutside ({49}:Finset ℕ) v t := evalBlock_frame (ops := ops) (by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have dx : t 49 = (denominator n : ℤ) := by simp [t,ops,evalBlock,Named.Op.lower,bank,Op.eval,denominator,vp',ni,n]
  have nx : t 48 = (numerator n : ℤ) := (keep 48 (by decide)).trans ((g 48 (by decide)).trans up)
  have pre := before.trans (keep.mono (show {49} ⊆ coinWrites by decide))
  obtain ⟨y,j,gcd,jc,fy,yv⟩ := GCD.steps (w := w) 94 48 49 t (numerator n) (denominator n)
    (by decide) (by decide) ((pre 12 (by decide)).trans zero) nx dx room ((pieces 40 le_rfl n le_rfl).trans width)
    ((den_size a).trans width)
  have full := pre.trans (fy.mono (show insert 94 GCD.scratch ⊆ coinWrites by decide))
  have gy : y 94 = (divisor n : ℤ) := by simpa [divisor,Int.natAbs_natCast] using yv
  obtain ⟨divide,fd,numQ,denQ,raw,clear⟩ := divide_run a y ((fy 48 (by decide)).trans nx) ((fy 49 (by decide)).trans dx)
    gy ((full 13 (by decide)).trans one) (pieces 40 le_rfl n le_rfl) room (Scalar.room a sz (by decide))
  let v' := evalBlock divideOps y
  have frame := full.trans (fd.mono (show {48,49,50,94} ⊆ coinWrites by decide))
  have less : (q n).den-1 ≤ denominator n := (Nat.sub_le ..).trans (by rw [(reduced n).2]; exact Nat.div_le_self ..)
  have maxB := (Nat.size_le_size less).trans (den_size a)
  have total : bits (↑(0+bits (↑((q n).den-1):ℤ)):ℤ) ≤ (w.env 0).width := by
    change (0+((q n).den-1).size).size ≤ _
    rw [Nat.zero_add]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (maxB.trans width)
  obtain ⟨z,k,log,kc,fl,len⟩ := BitLength.steps (w := w) 50 94 v' 0 (↑((q n).den-1 : ℕ) : ℤ) (by decide) (by decide) (by decide)
    ((frame 12 (by decide)).trans zero) ((frame 13 (by decide)).trans one) ((frame 14 (by decide)).trans two)
    raw clear room (maxB.trans width) total
  have path := first.seq (secondPow.seq ((Steps.block _ safe).seq (gcd.seq (divide.seq (log.seq (Steps.skip w _))))))
  refine ⟨_,_,path,?_,frame.trans (fl.mono (by decide)),(fl 48 (by decide)).trans numQ,(fl 49 (by decide)).trans denQ,?_⟩
  · change k ≤ 5*((q n).den-1).size+8 at kc
    have cmp := Nat.size_le_size less
    change j ≤ 12*(denominator n).size+10 at jc
    change 5*n+5+(5*n+5+(1+(j+(4+(k+0))))) ≤ 10*n+17*(denominator n).size+33
    omega
  · change z 50 = (0+((q n).den-1).size : ℕ) at len
    simpa only [Nat.zero_add,log_pred _ (q n).den_pos] using len

structure Output (a : Input) (m : Memory) : Prop where
  fee : m 45 = (overhead a.n a.S : ℕ)
  budget : m 44 = (Wcap a.n a.S : ℕ)
  trials : m 47 = (attempts a.n a.S : ℕ)
  coin : Coin a m

def writes := feeWrites ∪ coinWrites

theorem steps {w : Window} (a : Input) (m : Memory) {lev xs} (sz : sized w a lev xs)
    (room : 256 < w.hi) (dimRoom : a.n ≤ w.hi) (input : Inputs a m) :
    ∃ z k, Steps w Machine.tariffs m z k ∧
      k ≤ 10*a.n+5*(calls a.n a.S-1).size+17*(denominator a.n).size+107 ∧
      SameOutside writes m z ∧ Output a z := by
  obtain ⟨u,i,p,ic,fp,prices⟩ := amount a m sz room input
  obtain ⟨z,j,q,jc,fq,bits⟩ := coins a u sz room dimRoom ((fp 40 (by decide)).trans input.dim)
    ((fp 90 (by decide)).trans input.intensity) prices.forty prices.nineteen
    ((fp 12 (by decide)).trans input.zero) ((fp 13 (by decide)).trans input.one) ((fp 14 (by decide)).trans input.two)
  exact ⟨_,_,Sequence.append p q,by omega,(fp.mono Finset.subset_union_left).trans (fq.mono Finset.subset_union_right),
    (fq 45 (by decide)).trans prices.fee,(fq 44 (by decide)).trans prices.budget,(fq 47 (by decide)).trans prices.trials,bits⟩

end LinftySVP.Layered.Main.Impl.Merge.Tariff
