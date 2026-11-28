import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedGram
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRoot
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRational
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightFuelDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MV.Height FasterSVP.GDD26
open UniformPreparedScore (wq width_of)

private def ceilOps : Ops := [.sub 114 zero 112,.ediv 114 114 113,.sub 114 zero 114]
private def fuelOps : Ops := [inc fuel,inc fuel,inc fuel]
private noncomputable def ceilState (q : ℚ) := registerImage [(44,0),(112,q.num),(113,q.den)]
private noncomputable def bumpState (n : ℕ) := registerImage [(45,1),(230,n.sqrt)]

noncomputable def heightFuelWords {m r} (B : Mat m (r+1)) :=
  let a := ∑ j, gsSq B j
  let b := gsSq B (Fin.last r)
  let q := a/b
  max (2*max (wq a) (wq b)+1) (max (scalarTrace (block ceilOps) (ceilState q)).2.width
    (max (rootWords ⌈q⌉₊) (scalarTrace (block fuelOps) (bumpState ⌈q⌉₊)).2.width))

theorem heightFuelIn {m r} (B : Mat m (r+1)) :
    FragmentIn (seqs fuelParts) fuelRegs
      (fun v => Literals v ∧ Rational.Pair v 204 (∑ j,gsSq B j) ∧ Rational.Pair v 202 (gsSq B (Fin.last r)))
      (fun u => u fuel.val=(layerFuel B : ℤ))
      ⟨87+99*sumLimit (r+1) (gramWords B),257,heightFuelWords B⟩ := by
  apply runWithSpec (fun v h => fuel_path B v h.1 h.2.1 h.2.2)
  rintro w fit v ⟨lit,acc,last⟩
  let a := ∑ j, gsSq B j
  let b := gsSq B (Fin.last r)
  let q := a/b
  let W := max (wq a) (wq b)
  have cap : 257 ≤ w.hi := fit.1
  have words : max (2*W+1) (max (scalarTrace (block ceilOps) (ceilState q)).2.width
      (max (rootWords ⌈q⌉₊) (scalarTrace (block fuelOps) (bumpState ⌈q⌉₊)).2.width)) ≤ (w.env 0).width := fit.2
  obtain ⟨qW,cW,rW,bW⟩ := (by simpa only [max_le_iff] using words :
    2*W+1 ≤ (w.env 0).width ∧ (scalarTrace (block ceilOps) (ceilState q)).2.width ≤ (w.env 0).width ∧
    rootWords ⌈q⌉₊ ≤ (w.env 0).width ∧ (scalarTrace (block fuelOps) (bumpState ⌈q⌉₊)).2.width ≤ (w.env 0).width)
  obtain ⟨u,k,quot,_,fr,pair⟩ := qbinIn .div 112 sumSq square a b W (width_of _ (le_max_left ..)) (width_of _ (le_max_right ..))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) w ⟨cap,qW⟩ v ⟨lit,acc,last⟩
  have lu := local_literals (fr.mono (by decide : insert 112 (insert 113 (locals 44)) ⊆ locals 115)) lit
  have qv : Rational.Pair u 112 q := pair
  have agree : Agree {44,112,113} (ceilState q) u := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [ceilState,registerImage,Finsupp.update_apply,lu.1,qv.num,qv.den]
  obtain ⟨c,j,ceil⟩ := scalar_run (block ceilOps) _ u _ (by decide) agree w cap cW
  obtain rfl : c=evalBlock ceilOps u := (Physical.blockRun ceilOps u (by simp [ceilOps,Named.Op.lower])).memory ceil
  let c := evalBlock ceilOps u
  have pos (i : Fin (r+1)) : 0 ≤ gsSq B i := by unfold gsSq normSq; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have nonneg : 0≤q := div_nonneg (Finset.sum_nonneg fun _ _ => pos _) (pos _)
  have nat : c 114=(⌈q⌉₊ : ℤ) := by
    rw [← Int.ceil_toNat,Int.toNat_of_nonneg (Int.ceil_nonneg nonneg),Rat.ceil_def']
    simp [c,ceilOps,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lu.1,qv.num,(qv.den)]
  have uc : SameOutside ({114} : Finset ℕ) u c := evalBlock_frame
    (by simp [ceilOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have lc := local_literals (uc.mono (by decide : ({114}:Finset ℕ)⊆locals 115)) lu
  obtain ⟨e,l,root,_,ce,rf⟩ := isqrtIn ⌈q⌉₊ w ⟨cap,rW⟩ c ⟨nat,lc⟩
  have bump : Agree {45,230} (bumpState ⌈q⌉₊) e := by
    change e 230=_ at rf
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [bumpState,registerImage,Finsupp.update_apply,((ce 45 (by decide)).trans lc.2.1),rf]
  obtain ⟨out,n,add⟩ := scalar_run (block fuelOps) _ e _ (by decide) bump w cap bW
  have path : Steps w (seqs fuelParts) v out _ := quot.seq (ceil.seq (root.seq (add.seq (Steps.skip _ _))))
  exact ⟨_,_,path,(Executed.of_steps path) ▸ fuel_count B v lit acc last _ (gram_widths B).sq⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
