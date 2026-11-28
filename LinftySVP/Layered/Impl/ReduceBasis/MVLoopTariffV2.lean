import LinftySVP.Layered.Impl.ReduceBasis.MVCountedScanTime

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
open Algorithm Structured Kit ArrayKernel

theorem times_bound_path (i k len : R) (body : Text) (n : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ) (fee : ℕ → ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (highI : 46 < i.val) (highK : 46 < k.val)
    (freeI : i.val∉W) (freeK : k.val∉W) (freeOne : 45∉W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (step : ∀ j : Fin n, ∀ a : Memory, I j.val a → a i.val=(j.val : ℤ) →
      a k.val=((n-j.val : ℕ) : ℤ) → a 45=1 →
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ I (j.val+1) b ∧
        fee j.val+count body a ≤ fee (j.val+1))
    (m : Memory) (initial : I 0 m) (length : m len.val=(n : ℤ)) (zz : m 44=0) (oneVal : m 45=1) :
    ∃ v, Physical (times i k len body) m v ∧ SameOutside (cursors i k ∪ W) m v ∧ I n v ∧
      fee 0+count (times i k len body) m ≤ 5+5*n+fee n := by
  let C := cursors i k
  let tick : Ops := [inc i,dec k]
  let loop := Named.Stmt.whilePos k (.seq body (Layered.block tick))
  have ci : i.val∈C := by simp [C,cursors]
  have ck : k.val∈C := by simp [C,cursors]
  have ctlC : ctl∈C := by simp [C,cursors]
  have litC : 45∉C := by simp [C,cursors,show ctl=256 from rfl]; omega
  have go (rem j : ℕ) (eq : j+rem=n) (a : Memory) (inv : I j a)
      (xi : a i.val=(j : ℤ)) (xr : a k.val=(rem : ℤ)) (oneA : a 45=1) :
      ∃ u, Physical loop a u ∧ SameOutside (C∪W) a u ∧ I n u ∧
        fee j+count loop a ≤ 3+5*rem+fee n := by
    induction rem generalizing j a with
    | zero =>
      obtain rfl : j=n := by omega
      have off : ¬0<a k.val := by rw [xr]; decide
      have frame := (SameOutside.refl C a).update ctlC 1
      exact ⟨_,Physical.stop off,frame.mono Finset.subset_union_left,stable _ frame inv,
        by rw [show count loop a=3 from stop off]; omega⟩
    | succ rem ih =>
      have jlt : j<n := by omega
      have re : n-j=rem+1 := by omega
      obtain ⟨b,sub,fr,out,cost⟩ := step ⟨j,jlt⟩ a inv xi (re ▸ xr) oneA
      let c := evalBlock tick b
      have tickPath := Physical.blockRun tick b (by simp [tick,inc,dec,Named.Op.lower])
      have touch : writesIn C tick b := by simp [tick,inc,dec,writesIn,Named.Op.lower,bank,Op.writeAddress,ci,ck]
      have localFrame := evalBlock_frame touch
      have after := localFrame.update ctlC 1
      have bI := (fr i.val freeI).trans xi
      have bK := (fr k.val freeK).trans xr
      have bOne := (fr 45 freeOne).trans oneA
      have ic : c i.val=((j+1 : ℕ) : ℤ) := by
        simp [c,tick,inc,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik,bI,bOne]
      have kc : c k.val=(rem : ℤ) := by
        simp [c,tick,inc,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          Ne.symm ik,bK,bOne,show 45≠i.val by omega]
      have neqCtl (p : R) : p.val≠ctl := by have := p.isLt; change _≠256; omega
      obtain ⟨v,tail,frame,post,bound⟩ := ih (j+1) (by omega) (c.update ctl 1) (stable _ after out)
        (by simpa [Finsupp.update_apply,neqCtl] using ic) (by simpa [Finsupp.update_apply,neqCtl] using kc)
        ((after 45 litC).trans bOne)
      have on : 0<a k.val := by rw [xr]; positivity
      have each := sub.seq tickPath
      refine ⟨v,Physical.more on each tail,
        ((fr.mono Finset.subset_union_right).trans (after.mono Finset.subset_union_left)).trans frame,post,?_⟩
      rw [show loop=.whilePos k (.seq body (Layered.block tick)) from rfl,whileMore on each tail,
        seq sub tickPath,Executed.block tick b (by simp [tick,inc,dec,Named.Op.lower])]
      change fee j+(3+(count body a+2)+count loop (c.update ctl 1)) ≤ _
      change fee j+count body a ≤ fee (j+1) at cost
      omega
  let start : Ops := [.const i 0,mov k len]
  let a := evalBlock start m
  have st := Physical.blockRun start m (by simp [start,mov,Named.Op.lower])
  have touch : writesIn C start m := by simp [start,mov,writesIn,Named.Op.lower,bank,Op.writeAddress,ci,ck]
  have fr := evalBlock_frame touch
  obtain ⟨v,endRun,frame,post,total⟩ := go n 0 (by simp) a (stable _ fr initial)
    (by simp [a,start,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik])
    (by simp [a,start,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      Ne.symm il,show 44≠i.val by omega,length,zz]) ((fr 45 litC).trans oneVal)
  refine ⟨v,st.seq endRun,(fr.mono Finset.subset_union_left).trans frame,post,?_⟩
  change fee 0+count (.seq (Layered.block start) loop) m ≤ _
  rw [seq st endRun,Executed.block start m (by simp [start,mov,Named.Op.lower])]
  change fee 0+(2+count loop a) ≤ _
  omega

/-- Per-occurrence costs for the emitted two-counter loop. The accumulator
follows physical visits, including both control transfers and the final guard. -/
theorem times_bound (i k len : R) (body : Text) (n : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ) (fee : ℕ → ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (highI : 46 < i.val) (highK : 46 < k.val)
    (freeI : i.val∉W) (freeK : k.val∉W) (freeOne : 45∉W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (step : ∀ j : Fin n, ∀ a : Memory, I j.val a → a i.val=(j.val : ℤ) →
      a k.val=((n-j.val : ℕ) : ℤ) → a 45=1 →
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ I (j.val+1) b ∧
        fee j.val+count body a ≤ fee (j.val+1))
    (m : Memory) (initial : I 0 m) (length : m len.val=(n : ℤ)) (zz : m 44=0) (oneVal : m 45=1) :
    fee 0+count (times i k len body) m ≤ 5+5*n+fee n := by
  obtain ⟨_,_,_,_,bound⟩ :=
    times_bound_path i k len body n I W fee ik il highI highK freeI freeK freeOne stable step m initial length zz oneVal
  exact bound

theorem times_const_path {i k len : R} {t : Text} {n : ℕ} {P : ℕ → Memory → Prop} {D : Finset ℕ}
    (cost : ℕ) (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉D) (fk : k.val∉D) (fo : 45∉D)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → P j a → P j b)
    (visit : ∀ j : Fin n, ∀ a, P j.val a → a i.val=(j.val : ℤ) → a k.val=((n-j.val : ℕ) : ℤ) → a 45=1 →
      ∃ b, Physical t a b ∧ SameOutside D a b ∧ P (j.val+1) b ∧ count t a ≤ cost)
    (v : Memory) (entry : P 0 v) (num : v len.val=(n : ℤ)) (zero : v 44=0) (one : v 45=1) :
    ∃ u, Physical (times i k len t) v u ∧ SameOutside (cursors i k ∪ D) v u ∧ P n u ∧
      count (times i k len t) v ≤ 5+(5+cost)*n := by
  obtain ⟨u,run,frame,post,val⟩ := times_bound_path i k len t n P D (fun x => cost*x) ik il hi hk fi fk fo stable (by
    intro j a h ix rem lit
    obtain ⟨b,path,fr,post,time⟩ := visit j a h ix rem lit
    exact ⟨b,path,fr,post,by rw [Nat.mul_succ]; omega⟩) v entry num zero one
  exact ⟨u,run,frame,post,by simpa [Nat.add_mul,Nat.add_assoc] using val⟩

theorem times_const {i k len : R} {t : Text} {n : ℕ} {P : ℕ → Memory → Prop} {D : Finset ℕ}
    (cost : ℕ) (ik : i.val≠k.val) (il : i.val≠len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉D) (fk : k.val∉D) (fo : 45∉D)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → P j a → P j b)
    (visit : ∀ j : Fin n, ∀ a, P j.val a → a i.val=(j.val : ℤ) → a k.val=((n-j.val : ℕ) : ℤ) → a 45=1 →
      ∃ b, Physical t a b ∧ SameOutside D a b ∧ P (j.val+1) b ∧ count t a ≤ cost)
    (v : Memory) (entry : P 0 v) (num : v len.val=(n : ℤ)) (zero : v 44=0) (one : v 45=1) :
    count (times i k len t) v ≤ 5+(5+cost)*n := by
  obtain ⟨_,_,_,_,bound⟩ := times_const_path cost ik il hi hk fi fk fo stable visit v entry num zero one
  exact bound

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
