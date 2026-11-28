import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths
import LinftySVP.Layered.Impl.ReduceBasis.MVPower

/-! Uniform budgets for the counted machine `while` with a fixed iteration
count, the power-of-two kernel, a single heap word store and the vector
copy `copyZ`. Source words of the copy are fixed by the storage facts and
stay disjoint from the destination words being written. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedVector
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore UniformPreparedPick
set_option linter.unusedSimpArgs false

/-- A machine loop whose guard register counts down from a fixed `N`; the
budget is the sum of the finitely many per-iteration budgets. -/
theorem countdown (r : R) (body : Text) (D : Finset ℕ) (hc : ctl∈D) (N : ℕ) (I : ℕ → Memory → Prop)
    (guard : ∀ k u, I k u → u r.val=((N-k : ℕ) : ℤ)) (reset : ∀ k u, I k u → I k (u.update ctl 1))
    (step : ∀ k<N, Fragment body D (I k) (I (k+1))) (k : ℕ) (hk : k≤N) :
    Fragment (.whilePos r body) D (I k) (I N) := by
  induction h : N-k generalizing k with
  | zero =>
    obtain rfl : k=N := by omega
    exact Fragment.done (x := 0) (by decide) (fun u h => by simpa using guard k u h) hc (fun u h => reset k u h)
  | succ j ih =>
    exact Fragment.more (x := ((N-k : ℕ) : ℤ)) (by omega) (guard k) hc (fun u h => reset (k+1) u h) (step k (by omega))
      (ih (k+1) (by omega) (by omega))

theorem powerTwoU (arg dst : R) (n : ℕ) (P : Memory → Prop) (entry : ∀ u, P u → u arg.val=(n : ℤ))
    (lit : ∀ u, P u → Literals u) (dh : 52<dst.val) (ad : arg.val≠dst.val) :
    Fragment (powerTwo arg dst) {52,dst.val,ctl} P (fun u => u dst.val=((2^n : ℕ) : ℤ)) := by
  let D : Finset ℕ := {52,dst.val,ctl}
  obtain ⟨d44,d45,d52,d46,d256⟩ : dst.val≠44 ∧ dst.val≠45 ∧ dst.val≠52 ∧ dst.val≠46 ∧ dst.val≠256 := by omega
  let I (k : ℕ) (u : Memory) := u 52=((n-k : ℕ) : ℤ) ∧ u dst.val=((2^k : ℕ) : ℤ) ∧ Literals u
  have init : Fragment (block [.const dst 1,mov 52 arg]) D P (I 0) := by
    apply Fragment.uniformBlock (det := by simp [mov,Named.Op.lower])
    · intro a b ha hb
      simp [mov,zero,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
        Finsupp.update_apply,entry a ha,entry b hb,(lit a ha).1,(lit b hb).1,ad,d44.symm,Ne.symm ad,d46.symm]
    · intro u h
      have l := lit u h
      refine ⟨evalBlock_frame (by simp [D,mov,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_,?_,?_,?_⟩
      all_goals simp [mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,entry u h,l.1,l.2.1,l.2.2,
        ad,d44,d45,d52,d46,d44.symm,d45.symm,d52.symm,d46.symm,Ne.symm ad]
  have step (k : ℕ) (hk : k<n) : Fragment (block [.add dst dst dst,dec 52]) D (I k) (I (k+1)) := by
    apply Fragment.uniformBlock (det := by simp [dec,Named.Op.lower])
    · intro a b ha hb
      simp [dec,one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
        Finsupp.update_apply,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2.2.1,hb.2.2.2.1,d52,d45,d52.symm,d45.symm]
    · intro u h
      refine ⟨evalBlock_frame (by simp [D,dec,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_,?_,?_,?_⟩
      all_goals simp [dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
        h.2.2.2.2,d44,d45,d52,d44.symm,d45.symm,d52.symm,pow_succ]
      all_goals omega
  have loop := countdown 52 (block [.add dst dst dst,dec 52]) D (by simp [D]) n I (fun k u h => h.1)
    (fun k u h => ⟨by simpa [Finsupp.update_apply,show ctl=256 from rfl] using h.1,
      by simpa [Finsupp.update_apply,show ctl=256 from rfl,d256] using h.2.1,
      local_literals ((SameOutside.refl {ctl} u).update (by simp) 1 |>.mono (by decide : ({ctl} : Finset ℕ)⊆locals 50)) h.2.2⟩)
    step 0 (Nat.zero_le _)
  exact (init.seq (loop.seq (SlideSwitch.skip D (I n)))).weaken (fun _ => id) (fun _ h => h.2.1)

theorem setZU (dst i src : R) (P : Memory → Prop) (p j : ℕ) (z : ℤ) (hp : 257<p)
    (dv : ∀ u, P u → u dst.val=(p : ℤ)) (iv : ∀ u, P u → u i.val=(j : ℤ)) (zv : ∀ u, P u → u src.val=z)
    (no : src.val≠48) :
    Fragment (setZ dst i src) {48,p+j} P (fun u => u (p+j)=z) := by
  apply UniformSupport.block (det := by simp [Named.Op.lower])
  · intro a b ha hb
    simp [addr,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,dv a ha,dv b hb,iv a ha,iv b hb,(by omega),no,zv a ha,zv b hb]
  · intro u h
    exact setZ_path dst i src u p j z (dv u h) (iv u h) (zv u h) no

theorem copyZU {d} (dst src : R) (dp sp : ℕ) (z : Coeff d) (hi : 257<dp) (dh : 120≤dst.val) (sh : 120≤ src.val)
    (hz : sp=0 ∧ z=0 ∨ 257<sp) (sep : sp=0 ∨ sp+d≤dp ∨ dp+d≤ sp) (P : Memory → Prop)
    (destPtr : ∀ u, P u → u dst.val=(dp : ℤ)) (arg : ∀ u, P u → u src.val=(sp : ℤ))
    (dim : ∀ u, P u → u rank.val=(d : ℤ)) (lit : ∀ u, P u → Literals u) (read : ∀ u, P u → CoeffAt u sp z) :
    Fragment (copyZ dst src) (vecTemps ∪ words dp d) P (fun u => CoeffAt u dp z) := by
  let D := vecTemps ∪ words dp d
  let W : Finset ℕ := insert 118 (locals 50) ∪ ({48} ∪ words dp d)
  let I (_ : ℕ) (u : Memory) := Literals u ∧ u 161=(d : ℤ) ∧ u src.val=(sp : ℤ) ∧ u dst.val=(dp : ℤ) ∧
    (sp≠0 → ∀ j : Fin d, u (sp+j.val)=z j)
  have regOut (r : R) (hr : 120≤r.val) : r.val∉D := by
    have := r.isLt; simp [D,vecTemps,locals,words,show ctl=256 from rfl]; omega
  have keepI {k a b} (h : I k a) {E : Finset ℕ} (e : E⊆D) (fr : SameOutside E a b) : I k b := by
    have f := fr.mono e
    refine ⟨vector_literals hi f h.1,(f 161 (regOut 161 (by decide))).trans h.2.1,(f _ (regOut src sh)).trans h.2.2.1,
      (f _ (regOut dst dh)).trans h.2.2.2.1,fun nz j => (f _ ?_).trans (h.2.2.2.2 nz j)⟩
    rcases hz with ⟨e0,_⟩|hz
    · exact absurd e0 nz
    · rcases sep with e0|s|s
      · exact absurd e0 nz
      · simp [D,vecTemps,locals,words,show ctl=256 from rfl]; omega
      · simp [D,vecTemps,locals,words,show ctl=256 from rfl]; omega
  have step (k : Fin d) : Fragment (.seq (getZ 118 src 116) (setZ dst 116 118)) W
      (fun u => I k.val u ∧ u 116=(k.val : ℤ) ∧ u 117=((d-k.val : ℕ) : ℤ) ∧ u 45=1) (I (k.val+1)) := by
    let P0 (u : Memory) := I k.val u ∧ u 116=(k.val : ℤ) ∧ u 117=((d-k.val : ℕ) : ℤ) ∧ u 45=1
    let P1 (u : Memory) := I k.val u ∧ u 116=(k.val : ℤ) ∧ u 118=z k
    have g : Fragment (getZ 118 src 116) W P0 P1 := by
      have val : sp=0 ∧ z k=0 ∨ 257<sp ∧ ∀ u, P0 u → u (sp+k.val)=z k := by
        rcases hz with ⟨e0,z0⟩|hz
        · exact Or.inl ⟨e0,by simp [z0]⟩
        · exact Or.inr ⟨hz,fun u h => h.1.2.2.2.2 (by omega) k⟩
      apply SlideCount.retain (getZU 118 src 116 P0 sp k.val (z k) (fun u h => h.1.2.2.1) (fun u h => h.2.1) val)
        Finset.subset_union_left
      intro a b h fr out
      exact ⟨keepI (k := k.val) h.1 (by intro x hx; simp [D,vecTemps,locals] at hx ⊢; omega) fr,(fr 116 (by decide)).trans h.2.1,out⟩
    have s : Fragment (setZ dst 116 118) W P1 (I (k.val+1)) := by
      apply SlideCount.retain (setZU dst 116 118 P1 dp k.val (z k) hi (fun u h => h.1.2.2.2.1) (fun u h => h.2.1)
        (fun u h => h.2.2) (by decide)) (by
          intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          have := k.isLt
          rcases hx with rfl|rfl
          · simp [W]
          · simp [W,words]; try omega)
      intro a b h fr _
      exact keepI (k := k.val) h.1 (by
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        have := k.isLt
        rcases hx with rfl|rfl
        · simp [D,vecTemps,locals]
        · simp [D,words]; try omega) fr
    exact g.seq s
  have loop := UniformSupport.times 116 117 rank _ d I W (by decide) (by decide) (by decide) (by decide)
    (by simp [W,locals,words,show ctl=256 from rfl]; omega) (by simp [W,locals,words,show ctl=256 from rfl]; omega)
    (by simp [W,locals,words,show ctl=256 from rfl]; omega)
    (fun j a b fr h => keepI (k := j) h ((by decide : cursors 116 117⊆vecTemps).trans Finset.subset_union_left) fr) step
  have path : Fragment (copyZ dst src) D P (I d) := by
    apply SlideCount.retain (loop.weaken (fun u h => ⟨⟨lit u h,dim u h,arg u h,destPtr u h,fun nz j => by
        rcases read u h with ⟨e0,_⟩|⟨_,v⟩
        · exact absurd e0 nz
        · exact v j⟩,dim u h,(lit u h).1,(lit u h).2.1⟩) (fun _ => id)) (by
      intro x hx; simp [W,D,cursors,vecTemps,locals,words,show ctl=256 from rfl] at hx ⊢; omega)
    intro _ _ _ _ h; exact h
  have safe : ReadableDuring sp dp d := by
    rcases sep with e0|s|s
    · intro i nz; exact absurd e0 nz
    · exact ReadableDuring.left s
    · exact ReadableDuring.right s
  exact (both path (fun u h => copyZ_path dst src dp sp z u hi dh sh (destPtr u h) (arg u h) (dim u h) (lit u h)
    (read u h) safe)).weaken (fun _ => id) (fun _ h => h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedVector
