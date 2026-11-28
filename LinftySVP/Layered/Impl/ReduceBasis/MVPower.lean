import LinftySVP.Layered.Impl.ReduceBasis.MVDyadic
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceState

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem powerTwo_path (arg dst : R) (n : ℕ) (m : Memory) (entry : m arg.val=(n : ℤ)) (lit : Literals m)
    (dh : 52<dst.val) (ad : arg.val≠dst.val) :
    ∃ u, Physical (powerTwo arg dst) m u ∧ SameOutside {52,dst.val,ctl} m u ∧ u dst.val=(2^n : ℕ) := by
  let W : Finset ℕ := {52,dst.val,ctl}
  let os : Ops := [.const dst 1,mov 52 arg]
  let step : Ops := [.add dst dst dst,dec 52]
  let a := evalBlock os m
  have start := Physical.blockRun os m (by simp [os,mov,Named.Op.lower])
  have fr := evalBlock_frame (d := W) (ops := os) (m := m) (by simp [os,mov,W,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have count : a 52=(n : ℤ) := by
    simp [a,os,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ad,show 44≠dst.val by omega,entry,lit.1]
  have go (k v : ℕ) (a : Memory) (len : a 52=(k : ℤ)) (value : a dst.val=(v : ℤ)) (oneV : a 45=1) :
      ∃ u, Physical (.whilePos 52 (block step)) a u ∧ SameOutside W a u ∧ u dst.val=((v*2^k : ℕ) : ℤ) := by
    induction k generalizing v a with
    | zero =>
      refine ⟨_,Physical.stop (by simp [len]),(SameOutside.refl _ _).update (by simp [W]) 1,?_⟩
      simp [Finsupp.update_apply,show ctl=256 from rfl,show dst.val≠256 by have := dst.isLt; omega,value]
    | succ k ih =>
      let b := (evalBlock step a).update ctl 1
      have exec := Physical.blockRun step a (by simp [step,dec,Named.Op.lower])
      have f := (evalBlock_frame (d := W) (ops := step) (m := a) (by
        simp [step,dec,W,writesIn,Op.writeAddress,Named.Op.lower,bank])).update (by simp [W] : ctl∈W) 1
      have next : b 52=(k : ℤ) := by
        simp [b,step,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
          show 52≠dst.val by omega,show 45≠dst.val by omega,len,oneV]
      have val : b dst.val=((v*2 : ℕ) : ℤ) := by
        simp [b,step,dec,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
          show dst.val≠256 by have := dst.isLt; omega,show dst.val≠52 by omega,value]; ring
      obtain ⟨u,tail,last,answer⟩ := ih _ b next val ((f 45 (by simp [W,show ctl=256 from rfl]; omega)).trans oneV)
      refine ⟨u,Physical.more (r := 52) (by change 0 < a 52; rw [len]; positivity) exec tail,f.trans last,?_⟩
      simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using answer
  obtain ⟨u,loop,last,ans⟩ := go n 1 a count (by simp [a,os,mov,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,show dst.val≠52 by omega]) ((fr 45 (by simp [W,show ctl=256 from rfl]; omega)).trans lit.2.1)
  exact ⟨u,start.seq (loop.seq (Physical.skip _)),fr.trans last,by simpa using ans⟩

theorem Face.nonneg {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) : 0≤(C5.face B t V).out.1 := by
  rw [← Face.fold_eq]
  suffices ∀ r : Run (ℚ × Coeff d), 0≤r.out.1 → 0≤(V.foldl (Face.absorb B t) r).out.1 from this _ (by change (0 : ℚ) ≤ 0; exact le_rfl)
  induction V with
  | nil => exact fun _ h => h
  | cons z zs ih =>
    intro r h; apply ih
    change 0≤(Face.choose r.out (faceRatio B t z) z).1
    unfold Face.choose
    split
    · exact h.trans (le_of_lt (by assumption))
    · exact h

theorem ceil_size {a : ℚ} (pos : 0≤a) : (-((-a.num)/(a.den : ℤ))).natAbs.size=(⌈a⌉₊).size := by
  rw [← Rat.ceil_def',← Int.ceil_toNat]
  congr 1
  have := Int.ceil_nonneg pos
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
