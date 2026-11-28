import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedScalar
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightRootDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformVEnum.Scalar (check)
open private Height.narrow_path from LinftySVP.Layered.Impl.ReduceBasis.MVRoot

/-- Fill the known scalar input registers of a reference trace. -/
noncomputable def registerImage (xs : List (ℕ × ℤ)) : Memory :=
  xs.foldr (fun rz rest => rest.update rz.1 rz.2) 0

theorem scalar_run (t : Text) (ref u : Memory) (S : Finset ℕ)
    (ok : (check t S).isSome = true) (pre : Agree S ref u) (w : Window)
    (space : 257 ≤ w.hi) (words : (scalarTrace t ref).2.width ≤ (w.env 0).width) :
    ∃ v k, Steps w t u v k := by
  obtain ⟨U,success⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨v,k,path,_⟩ := scalarIn t ref success w ⟨(scalar_top t ref success).trans space,words⟩ u pre
  exact ⟨v,k,path⟩

private noncomputable def rootState (x lo hi : ℕ) :=
  registerImage [(44,0),(45,1),(46,2),(53,lo),(54,hi),(114,x)]

/-- Only the numeric interval endpoints vary in this maximum. The address
allowance is the fixed 257-word register and control bank. -/
noncomputable def rootWords (x : ℕ) : ℕ :=
  max (x+2).size (Finset.univ.sup (fun ij : Fin (2*x+3) × Fin (2*x+3) =>
    (scalarTrace Height.rootStep (rootState x ij.1.val ij.2.val)).2.width))

private theorem rootLoop {w : Window} (x : ℕ) (space : 257 ≤ w.hi)
    (wide : rootWords x ≤ (w.env 0).width) (fuel lo hi : ℕ) (gap : hi-lo ≤ fuel)
    (bound : fuel ≤ x+1) (positive : lo < hi) (floor : lo ≤ x.sqrt ∧ x.sqrt < hi)
    (a : Memory) (src : a 114=(x : ℤ)) (left : a 53=(lo : ℤ)) (right : a 54=(hi : ℤ))
    (pending : a 55=((hi-lo-1 : ℕ) : ℤ)) (lit : Literals a) :
    ∃ v k, Steps w (.whilePos (55 : R) Height.rootStep) a v k ∧ Literals v ∧ v 53=(x.sqrt : ℤ) := by
  induction fuel generalizing lo hi a with
  | zero => omega
  | succ fuel ih =>
    have dy : bits (a 55) ≤ (w.env 0).width := by
      rw [pending]
      exact (Nat.size_le_size (by omega : hi-lo-1 ≤ x+2)).trans ((le_max_left ..).trans wide)
    by_cases on : lo+1 < hi
    · have rootLe := Nat.sqrt_le_self x
      let i : Fin (2*x+3) := ⟨lo,by omega⟩
      let j : Fin (2*x+3) := ⟨hi,by omega⟩
      let f := fun ij : Fin (2*x+3) × Fin (2*x+3) => (scalarTrace Height.rootStep
        (rootState x ij.1.val ij.2.val)).2.width
      have words := (Finset.le_sup (f := f) (Finset.mem_univ (i,j))).trans ((le_max_right ..).trans wide)
      have agree : Agree {44,45,46,53,54,114} (rootState x lo hi) a := by
        intro r hr
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [rootState,registerImage,Finsupp.update_apply,lit.1,lit.2.1,lit.2.2,left,right,src]
      obtain ⟨b,k,step⟩ := scalar_run Height.rootStep _ a _ (by decide) agree w space words
      obtain ⟨v,l',r',ref,fr,vl,vr,vn,lt,fl,fh,less⟩ :=
        Height.narrow_path x lo hi a src left right on floor lit
      obtain rfl : b = v := ref.memory step
      have reset := fr.update (by decide : ctl ∈ Height.rootRegs) 1
      have vl' : (b.update ctl 1) 53 = (l' : ℤ) := by simpa [Finsupp.update_apply,show ctl=256 from rfl] using vl
      have vr' : (b.update ctl 1) 54 = (r' : ℤ) := by simpa [Finsupp.update_apply,show ctl=256 from rfl] using vr
      have vn' : (b.update ctl 1) 55 = ((r'-l'-1 : ℕ) : ℤ) := by simpa [Finsupp.update_apply,show ctl=256 from rfl] using vn
      obtain ⟨c,jc,tail,lv,val⟩ := ih l' r' (by omega) (by omega) lt ⟨fl,fh⟩ _ ((reset 114 (by decide)).trans src)
        vl' vr' vn' (local_literals (reset.mono (by decide : Height.rootRegs ⊆ locals 58)) lit)
      exact ⟨c,_,Steps.whileMore (by change 0<a 55; rw [pending]; omega) space dy step tail,lv,val⟩
    · have eq : hi-lo-1=0 := by omega
      have keep := (SameOutside.refl Height.rootRegs a).update (by decide : ctl ∈ Height.rootRegs) 1
      exact ⟨_,_,Steps.whileDone (by change ¬0<a 55; rw [pending,eq]; decide) space dy,
        local_literals (keep.mono (by decide : Height.rootRegs ⊆ locals 58)) lit,by
          have eqLo : lo=x.sqrt := by omega
          simpa [Finsupp.update_apply,show ctl=256 from rfl,eqLo] using left⟩

theorem isqrtIn (x : ℕ) : FragmentIn (Height.isqrt 114 Height.fuel) (insert Height.fuel.val Height.rootRegs)
    (fun u => u 114=(x : ℤ) ∧ Literals u) (fun u => u Height.fuel.val=(x.sqrt : ℤ))
    ⟨7+13*x.size,257,rootWords x⟩ := by
  rintro w fit m ⟨src,lit⟩
  have cap : 256 < w.hi := fit.1
  have bound : (x+2).size ≤ (w.env 0).width := (le_max_left ..).trans fit.2
  have xw : addressBits x ≤ (w.env 0).width := (Nat.size_le_size (by omega : x ≤ x+2)).trans bound
  have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := (Nat.size_le_size (by omega : 1 ≤ x+2)).trans bound
  let os : Ops := [.const 53 0,.add 54 114 one,mov 55 114]
  have safe : safeBlock w os m := by
    simp (disch := omega) [os,one,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,src,lit.1,lit.2.1,xw,w0,w1] <;> omega
  let a := evalBlock os m
  have fr : SameOutside Height.rootRegs m a := evalBlock_frame (by
    simp [os,mov,Height.rootRegs,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have vals : a 53=0 ∧ a 54=((x+1 : ℕ) : ℤ) ∧ a 55=(x : ℤ) := by
    simp [a,os,mov,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,src,lit.1,lit.2.1]
  obtain ⟨b,k,loop,bl,value⟩ := rootLoop x fit.1 fit.2 (x+1) 0 (x+1) (by omega) le_rfl (by omega)
    ⟨Nat.zero_le _,Nat.lt_succ_of_le (Nat.sqrt_le_self x)⟩ a ((fr _ (by decide)).trans src) vals.1 vals.2.1
    (by simpa using vals.2.2) (local_literals (fr.mono (by decide : Height.rootRegs ⊆ locals 58)) lit)
  have last : safeOp w ((b : Memory)) ((mov Height.fuel 53).lower bank 0) := by
    have sw : addressBits x.sqrt ≤ (w.env 0).width := (Nat.size_le_size (Nat.sqrt_le_self x)).trans xw
    simp (disch := omega) [safeOp,mov,Height.fuel,zero,Named.Op.lower,bank,Op.instruction,
      memoryAddresses,operands,bl.1,value,sw,w0] <;> omega
  have fin := Steps.atom _ (by simp [mov,Named.Op.lower]) last
  have path : Steps w (Height.isqrt 114 Height.fuel) m _ _ := (Steps.block os safe).seq (loop.seq (fin.seq (Steps.skip _ _)))
  obtain ⟨v,ref,frame,out⟩ := Height.sqrt_path x m src lit
  exact ⟨v,_,ref.memory path ▸ path,(Executed.of_steps path) ▸ Height.sqrt_count x m src lit,frame,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
