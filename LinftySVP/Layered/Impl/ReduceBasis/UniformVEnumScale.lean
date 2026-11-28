import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPInit

/-! Uniform reads in the CVP dyadic preparation. The old contents of the
level, scale, fuel and work registers are unrestricted. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private def doubling (dst : R) : Ops := [.add dst dst dst,dec 52]
private def digits (dst : R) (n a : ℕ) (u : Memory) : Prop :=
  u 52=(n : ℤ) ∧ u dst.val=(a : ℤ) ∧ u 45=1

private theorem doubleLoop (dst : R) (safe : 52<dst.val) (n a : ℕ) :
    Fragment (.whilePos 52 (block (doubling dst))) {52,dst.val,ctl} (digits dst n a)
      (fun v => v dst.val=((a*2^n : ℕ) : ℤ)) := by
  let D : Finset ℕ := {52,dst.val,ctl}
  have dc : dst.val≠ctl := by change _≠256; omega
  have reset (k b : ℕ) (u : Memory) (h : digits dst k b u) : digits dst k b (u.update ctl 1) := by
    simpa [digits,Finsupp.update_apply,dc,show ctl=256 from rfl,show dst.val≠256 by omega] using h
  induction n generalizing a with
  | zero =>
    exact Fragment.done (r := 52) (x := 0) (by decide) (fun _ h => h.1) (by simp)
      (fun u h => by simpa [Finsupp.update_apply,dc] using h.2.1)
  | succ n ih =>
    let P := digits dst (n+1) a
    let Q := digits dst n (a*2)
    have tick : Fragment (block (doubling dst)) D P Q := by
      apply Fragment.uniformBlock (det := by simp [doubling,dec,Named.Op.lower])
      · intro u v h g
        simp [doubling,dec,one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
          memoryAddresses,operands,Finsupp.update_apply,h.1,g.1,h.2.1,g.2.1,h.2.2,g.2.2,
          show 52≠dst.val by omega,show 45≠dst.val by omega]
      · intro u h
        refine ⟨evalBlock_frame (by simp [D,doubling,dec,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
        simp [Q,digits,doubling,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          h.1,h.2.1,h.2.2,show 52≠dst.val by omega,show dst.val≠52 by omega,show 45≠dst.val by omega]
        ring
    have next := Fragment.more (r := 52) (x := ((n+1 : ℕ) : ℤ)) (by positivity)
      (fun _ (h : P _) => h.1) (by simp [D]) (reset n (a*2)) tick (ih (a*2))
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm 2 (2^n)] using next

theorem powerTwoU (arg dst : R) (n : ℕ) (dh : 52<dst.val) (ad : arg.val≠dst.val) :
    Fragment (powerTwo arg dst) {52,dst.val,ctl} (fun u => u arg.val=(n : ℤ) ∧ Literals u)
      (fun v => v dst.val=((2^n : ℕ) : ℤ)) := by
  let os : Ops := [.const dst 1,mov 52 arg]
  let P (u : Memory) := u arg.val=(n : ℤ) ∧ Literals u
  let D : Finset ℕ := {52,dst.val,ctl}
  have initial : Fragment (block os) D P (digits dst n 1) := by
    apply Fragment.uniformBlock (det := by simp [os,mov,Named.Op.lower])
    · intro u v h g
      simp [os,mov,zero,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,ad,show 44≠dst.val by omega,h.1,g.1,h.2.1,g.2.1]
    · intro u h
      refine ⟨evalBlock_frame (by simp [D,os,mov,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
      simp [digits,os,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ad,
        show dst.val≠52 by omega,show 44≠dst.val by omega,show 45≠dst.val by omega,h.1,h.2.1,h.2.2.1]
  apply (initial.seq ((doubleLoop dst dh n 1).seq (SlideSwitch.skip D _))).weaken (fun _ => id)
  intro v h
  simpa only [one_mul] using h

def ScaleInput (q : ℚ) (d : ℕ) (u : Memory) : Prop :=
  Rational.Pair u 132 q ∧ u rank.val=(d : ℤ) ∧ Literals u

def ScaleOutput (q : ℚ) (d : ℕ) (v : Memory) : Prop :=
  let k := (⌈q⌉₊).size
  v CVP.levels.val=((k+1 : ℕ) : ℤ) ∧ v Walk.scale.val=((2^k : ℕ) : ℤ) ∧ v Walk.fuel.val=((2^d : ℕ) : ℤ)

theorem scaleU (q : ℚ) (hq : 0≤q) (d : ℕ) :
    Fragment (seqs CVP.scaleParts) CVP.scaleWrites (ScaleInput q d) (ScaleOutput q d) := by
  let os : Ops := [.sub 179 zero Face.ratio,.ediv 179 179 (Face.ratio+1),.sub 179 zero 179]
  let z := -((-q.num)/(q.den : ℤ))
  let k := (⌈q⌉₊).size
  let K (u : Memory) := u rank.val=(d : ℤ) ∧ Literals u
  have keepK {a b : Memory} {E : Finset ℕ} (h : K a) (sub : E⊆CVP.scaleWrites) (fr : SameOutside E a b) : K b :=
    let f := fr.mono sub
    ⟨(f _ (by decide)).trans h.1,⟨(f 44 (by decide)).trans h.2.1,(f 45 (by decide)).trans h.2.2.1,
      (f 46 (by decide)).trans h.2.2.2⟩⟩
  have first : Fragment (block os) CVP.scaleWrites (ScaleInput q d) (fun u => K u ∧ u 179=z) := by
    apply Fragment.uniformBlock (det := by simp [os,Named.Op.lower])
    · intro a b h g
      simp [os,zero,Face.ratio,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,h.1.num,h.1.den,g.1.num,g.1.den,h.2.2.1,g.2.2.1]
    · intro u h
      have fr := evalBlock_frame (m := u) (d := CVP.scaleWrites) (ops := os)
        (by simp [os,CVP.scaleWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
      exact ⟨fr,keepK h.2 (by rfl) fr,by
        simp [os,z,Face.ratio,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.num,h.1.den,h.2.2.1]⟩
  have meter : Fragment (bitLength 179 CVP.levels) CVP.scaleWrites (fun u => K u ∧ u 179=z)
      (fun u => K u ∧ u CVP.levels.val=(k : ℤ)) := by
    apply SlideCount.retain ((SlideMemory.uniformPaid (SlideMeasure.bitMeter 179 CVP.levels z)).weaken
      (fun _ h => ⟨h.1.2,h.2⟩) (fun _ => id)) (by decide)
    intro a b h fr v
    exact ⟨keepK h.1 (by decide) fr,by simpa only [z,k,ceil_size hq] using v⟩
  have sc : Fragment (powerTwo CVP.levels Walk.scale) CVP.scaleWrites (fun u => K u ∧ u CVP.levels.val=(k : ℤ))
      (fun u => K u ∧ u CVP.levels.val=(k : ℤ)) := by
    apply SlideCount.retain ((powerTwoU CVP.levels Walk.scale k (by decide) (by decide)).weaken
      (fun _ h => ⟨h.2,h.1.2⟩) (fun _ => id)) (by decide)
    intro a b h fr _
    exact ⟨keepK h.1 (by decide) fr,(fr _ (by decide)).trans h.2⟩
  have incL : Fragment (op (inc CVP.levels)) CVP.scaleWrites (fun u => K u ∧ u CVP.levels.val=(k : ℤ)) K := by
    apply SlideSwitch.atom (det := by simp [inc,Named.Op.lower])
    · intro u v h g
      simp [inc,one,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.2,g.2,h.1.2.2.1,g.1.2.2.1]
    · intro u h
      have f := (SameOutside.refl CVP.scaleWrites u).update (by decide : CVP.levels.val∈CVP.scaleWrites)
        (u CVP.levels.val+u 45)
      exact ⟨f,keepK h.1 (by rfl) f⟩
  have fuel := SlideCount.retain ((powerTwoU rank Walk.fuel d (by decide) (by decide)).weaken
    (P' := K) (fun _ h => h) (fun _ => id)) (by decide : _⊆CVP.scaleWrites) (fun _ _ _ _ _ => trivial)
  have path := first.seq (meter.seq (sc.seq (incL.seq (fuel.seq (SlideSwitch.skip _ _)))))
  apply (UniformPreparedPick.both (t := seqs CVP.scaleParts) path (Q := ScaleOutput q d) ?_).weaken (fun _ => id) (fun _ h => h.2)
  intro u h
  exact CVP.scale_path u q hq d h.1 h.2.1 h.2.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
