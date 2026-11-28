import LinftySVP.Layered.Impl.Merge.KeyRows
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticGCD

/-! Euclid on registers 209--211. This is the same subprogram used to reduce
the public retention probability and to normalize every retained coordinate. -/
namespace LinftySVP.Layered.Main.Impl.Merge.GCD
open Algorithm Structured Kit
open Machine (Reg)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_zero gcdIterations_step gcdIterations_le_size)

abbrev ops : Ops := [.emod 211 209 210,Machine.mov 209 210,Machine.mov 210 211]
def scratch : Finset ℕ := {209,210,211,ctl}

theorem euclid {w : Window} (m : Memory) (a b : ℕ) (hw : 256 < w.hi) (zero : m 12 = 0)
    (ma : m 209 = a) (mb : m 210 = b) (wa : a.size ≤ (w.env 0).width) (wb : b.size ≤ (w.env 0).width) :
    ∃ z, Steps w (.whilePos 210 (block ops)) m z (6*gcdIterations a b+3) ∧
      SameOutside scratch m z ∧ z 209 = (a.gcd b : ℕ) := by
  induction b using Nat.strong_induction_on generalizing a m with
  | h b ih =>
    have bw : bits (m 210) ≤ (w.env 0).width := mb ▸ wb
    by_cases empty : b = 0
    · subst b
      have quit := Steps.whileDone (r := (210 : Reg)) (body := block ops) (m := m)
        (by change ¬0 < m 210; omega) hw bw
      refine ⟨_,by simpa only [gcdIterations_zero,Nat.mul_zero,Nat.zero_add] using quit,
        (SameOutside.refl scratch m).update (by decide) 1,?_⟩
      simpa [Finsupp.update_apply,show ctl = 256 from rfl] using ma
    have less := Nat.mod_lt a (Nat.pos_of_ne_zero empty)
    have modW : (a%b).size ≤ _ := (Nat.size_le_size less.le).trans wb
    have modI : (a:ℤ)%(b:ℤ) = (↑(a%b) : ℤ) := rfl
    have aa : addressBits a ≤ _ := wa
    have bb : addressBits b ≤ _ := wb
    have mm : bits ((a:ℤ)%(b:ℤ)) ≤ (w.env 0).width := modI ▸ modW
    let u := evalBlock ops m
    have safe : safeBlock w ops m := by
      simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
        Finsupp.update_apply,operands,memoryAddresses,ma,mb,zero,aa,bb,mm,show bits (0:ℤ)=0 from rfl]; omega
    have frame : SameOutside scratch m u := evalBlock_frame (ops := ops)
      (by simp [ops,Machine.mov,scratch,writesIn,Named.Op.lower,bank,Op.writeAddress])
    let t := u.update ctl 1
    have keep : SameOutside scratch m t := frame.update (by decide) 1
    have vals : t 209 = b ∧ t 210 = (a%b : ℕ) := by
      simp [t,u,ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,
        Finsupp.update_apply,show ctl = 256 from rfl,ma,mb,zero]
    obtain ⟨z,rest,fr,result⟩ := ih (a%b) less t b ((keep 12 (by decide)).trans zero) vals.1 vals.2 wb modW
    have run := Steps.whileMore (r := (210 : Reg)) (m := m) (by change 0 < m 210; omega) hw bw (Steps.block _ safe) rest
    refine ⟨_,?_,keep.trans fr,?_⟩
    · rw [gcdIterations_step _ _ empty]
      convert run using 1; change 6*(_+1)+3 = 1+3+2+(6*_+3); omega
    · rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b) b]; exact result

private theorem positive_copy {w : Window} {m : Memory} (x : ℤ) (neg : m 211 = -x)
    (raw : m 209 = x) (zero : m 12 = 0) (room : 256 < w.hi) (bound : bits x ≤ (w.env 0).width) :
    ∃ z j, Steps w (.ifPos 211 (.atom (Machine.mov 209 211)) .skip) m z j ∧ j ≤ 3 ∧
      SameOutside ({209,ctl} : Finset ℕ) m z ∧ z 209 = (x.natAbs : ℤ) := by
  have wb : bits (-x) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using bound
  have test : bits (m 211) ≤ _ := neg ▸ wb
  by_cases sign : x < 0
  · have atom := Steps.atom (w := w) (m := m) (Machine.mov 209 211) (by simp [Machine.mov,Named.Op.lower]) (by
      simp [Machine.mov,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,neg,zero,wb,show bits (0:ℤ)=0 from rfl]
      omega)
    exact ⟨_,2,Steps.ifTrue (r := (211 : Reg)) (by change 0 < m 211; omega) room test atom,by decide,
      (SameOutside.refl _ m).update (a := 209) (by decide) _,
      by simp [Machine.mov,Named.Op.lower,bank,Op.eval,neg,zero,Int.ofNat_natAbs_of_nonpos sign.le]⟩
  · refine ⟨_,3,Steps.ifFalse (r := (211 : Reg)) (m := m) (by change ¬0 < m 211; omega)
      room test (Steps.skip w m),le_rfl,(SameOutside.refl _ m).update (a := ctl) (by decide) 1,?_⟩
    simpa [show ctl = 256 from rfl,Finsupp.update_apply,Int.natAbs_of_nonneg (le_of_not_gt sign)] using raw

/-- Scratch may contain arbitrary words on entry. The divisor may be zero;
the copy out happens after the actual terminating test. -/
theorem steps {w : Window} (dst x y : Reg) (m : Memory) (a : ℤ) (b : ℕ)
    (nomix : y.val ≠ 209 ∧ y.val ≠ 211) (xclean : x.val ≠ 209)
    (zero : m 12 = 0) (X : m x.val = a) (Y : m y.val = b) (room : 256 < w.hi)
    (wa : bits a ≤ (w.env 0).width) (wb : b.size ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.gcd dst x y) m z k ∧ k ≤ 12*b.size+10 ∧
      SameOutside (insert dst.val scratch) m z ∧ z dst.val = (a.natAbs.gcd b : ℕ) := by
  let start : Ops := [Machine.mov 209 x,.sub 211 12 x,Machine.mov 210 y]
  let u := evalBlock start m
  have bb : addressBits b ≤ _ := wb
  obtain ⟨y₁,y₂⟩ := nomix
  have safe : safeBlock w start m := by
    simp (disch := omega) [start,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,zero,X,Y,xclean,y₁,y₂,wa,bb,show bits (0:ℤ)=0 from rfl]; omega
  have fr : SameOutside scratch m u := evalBlock_frame (ops := start)
    (by simp [start,Machine.mov,writesIn,scratch,Named.Op.lower,bank,Op.writeAddress])
  have vals : u 209 = a ∧ u 211 = -a ∧ u 210 = b := by
    simp [u,start,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,X,Y,xclean,y₁,y₂]
  obtain ⟨v,j,sgn,jc,f,pos⟩ := positive_copy a vals.2.1 vals.1 ((fr 12 (by decide)).trans zero) room wa
  have together := fr.trans (f.mono (show {209,ctl} ⊆ scratch by decide))
  obtain ⟨z,loop,fr',res⟩ := euclid v a.natAbs b room ((together 12 (by decide)).trans zero)
    pos ((f 210 (by decide)).trans vals.2.2) wa wb
  have gcdBound : addressBits (a.natAbs.gcd b) ≤ (w.env 0).width := by
    by_cases b0 : b=0
    · rw [b0,Nat.gcd_zero_right]; exact wa
    · exact (Nat.size_le_size (Nat.gcd_le_right _ (Nat.pos_of_ne_zero b0))).trans wb
  have zzero := (fr' 12 (by decide)).trans ((together 12 (by decide)).trans zero)
  have put := Steps.atom (w := w) (m := z) (Machine.mov dst 209) (by simp [Machine.mov,Named.Op.lower]) (by
    simp [Machine.mov,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,res,zzero,gcdBound,show bits (0:ℤ)=0 from rfl]; omega)
  refine ⟨_,_,((Steps.block _ safe).seq (sgn.seq (loop.seq (put.seq (Steps.skip w _))))),?_,?_,?_⟩
  · have lim := gcdIterations_le_size a.natAbs b
    change 3+(j+(6*_+3+(1+0))) ≤ _; omega
  · simpa [Machine.mov,Named.Op.lower,bank,Op.eval] using
      ((together.trans fr').mono (show scratch ⊆ insert dst.val scratch from Finset.subset_insert ..)).update
        (a := dst.val) (by simp) (z 209 + z 12)
  · simp [Machine.mov,Named.Op.lower,bank,Op.eval,res,zzero]

end LinftySVP.Layered.Main.Impl.Merge.GCD
