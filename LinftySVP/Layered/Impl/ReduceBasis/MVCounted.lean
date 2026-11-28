import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit

def cursors (i k : R) : Finset ℕ := {i.val,k.val,ctl}

/-- The invariant is allowed to depend on all caller data and the loop
accumulator. Only the two cursors and the compiler transfer cell are hidden. -/
theorem times_path (i k len : R) (body : Text) (n : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ)
    (ik : i.val≠k.val) (il : i.val≠len.val) (highI : 46 < i.val) (highK : 46 < k.val)
    (freeI : i.val∉W) (freeK : k.val∉W) (freeOne : 45∉W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (step : ∀ j : Fin n, ∀ a : Memory, I j.val a → a i.val=(j.val : ℤ) →
      a k.val=((n-j.val : ℕ) : ℤ) → a 45=1 →
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ I (j.val+1) b)
    (m : Memory) (initial : I 0 m) (length : m len.val=(n : ℤ)) (zz : m 44=0) (oneVal : m 45=1) :
    ∃ v, Physical (times i k len body) m v ∧ SameOutside (cursors i k ∪ W) m v ∧ I n v := by
  let C := cursors i k
  let D := C ∪ W
  let tick : Ops := [inc i,dec k]
  let loop := Named.Stmt.whilePos k (.seq body (block tick))
  have ci : i.val∈C := by simp [C,cursors]
  have ck : k.val∈C := by simp [C,cursors]
  have ctlC : ctl∈C := by simp [C,cursors]
  have litC : 45∉C := by simp [C,cursors,show ctl=256 from rfl]; omega
  have go (rem j : ℕ) (eq : j+rem=n) (a : Memory) (inv : I j a)
      (xi : a i.val=(j : ℤ)) (xr : a k.val=(rem : ℤ)) (oneA : a 45=1) :
      ∃ u, Physical loop a u ∧ SameOutside D a u ∧ I n u := by
    induction rem generalizing j a with
    | zero =>
      obtain rfl : j=n := by omega
      have fr := (SameOutside.refl C a).update ctlC 1
      exact ⟨_,Physical.stop (by rw [xr]; decide),fr.mono Finset.subset_union_left,stable _ fr inv⟩
    | succ rem ih =>
      have jlt : j<n := by omega
      have re : n-j=rem+1 := by omega
      obtain ⟨b,sub,fr,out⟩ := step ⟨j,jlt⟩ a inv xi (re ▸ xr) oneA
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
      obtain ⟨v,tail,last,ans⟩ := ih (j+1) (by omega) (c.update ctl 1) (stable _ after out)
        (by simpa [Finsupp.update_apply,neqCtl] using ic) (by simpa [Finsupp.update_apply,neqCtl] using kc)
        ((after 45 litC).trans bOne)
      exact ⟨v,Physical.more (by rw [xr]; positivity) (sub.seq tickPath) tail,
        ((fr.mono Finset.subset_union_right).trans (after.mono Finset.subset_union_left)).trans last,ans⟩
  let start : Ops := [.const i 0,mov k len]
  let a := evalBlock start m
  have st := Physical.blockRun start m (by simp [start,mov,Named.Op.lower])
  have touch : writesIn C start m := by simp [start,mov,writesIn,Named.Op.lower,bank,Op.writeAddress,ci,ck]
  have fr := evalBlock_frame touch
  obtain ⟨v,endRun,ef,h⟩ := go n 0 (by simp) a (stable _ fr initial)
    (by simp [a,start,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik])
    (by simp [a,start,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      Ne.symm il,show 44≠i.val by omega,length,zz]) ((fr 45 litC).trans oneVal)
  exact ⟨v,st.seq endRun,(fr.mono Finset.subset_union_left).trans ef,h⟩

/-- Run a counted loop whose body advances the model and whose cursor updates
preserve it. The loop carries the caller's frame across every iteration. -/
theorem framedTimes (i k len : R) (body : Text) (n : ℕ) (D W : Finset ℕ) (P : ℕ → Memory → Prop)
    {m a : Memory} (frame : SameOutside D m a) (init : P 0 a) (size : a len.val=(n : ℤ))
    (zero : a 44=0) (one : a 45=1)
    (stable : ∀ j {b c}, SameOutside (cursors i k) b c → P j b → P j c)
    (visit : ∀ j : Fin n, ∀ b, SameOutside D m b → P j.val b → b i.val=(j.val : ℤ) →
      ∃ c, Physical body b c ∧ SameOutside W b c ∧ P (j.val+1) c)
    (regs : (i.val ≠ k.val) ∧ (i.val ≠ len.val) ∧ (46 < i.val) ∧ (46 < k.val) := by decide)
    (free : i.val∉W ∧ k.val∉W ∧ 45∉W := by decide)
    (controls : cursors i k⊆D := by decide) (writes : W⊆D := by decide) :
    ∃ b, Physical (times i k len body) a b ∧ SameOutside D m b ∧ P n b := by
  let I j b := SameOutside D m b ∧ P j b
  obtain ⟨b,run,_,fr,post⟩ := times_path i k len body n I W regs.1 regs.2.1 regs.2.2.1 regs.2.2.2
    free.1 free.2.1 free.2.2
    (fun j _ _ f h => ⟨h.1.trans (f.mono controls),stable j f h.2⟩) (fun j u h ix _ _ => by
      obtain ⟨v,go,f,p⟩ := visit j u h.1 h.2 ix
      exact ⟨v,go,f,h.1.trans (f.mono writes),p⟩) a ⟨frame,init⟩ size zero one
  exact ⟨b,run,fr,post⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
