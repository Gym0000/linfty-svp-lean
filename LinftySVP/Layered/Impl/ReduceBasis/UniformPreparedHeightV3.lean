import LinftySVP.Layered.Impl.Grid.Link
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightFront
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightSum
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightFuel

/-! Positive-rank height at an actual caller. Its saved descriptors are
priced explicitly, including the original target. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MV.Height

theorem appendSteps {xs ys : List Text} {w a b c i j}
    (x : Steps w (seqs xs) a b i) (y : Steps w (seqs ys) b c j) :
    Steps w (seqs (xs++ys)) a c (i+j) :=
  LinftySVP.Layered.Main.Impl.Grid.Link.steps (fun pc => (LinftySVP.Layered.Main.Impl.Grid.Link.fragment_seq _ _ pc).trans (MV.fragment_append xs ys pc).symm) (x.seq y)

noncomputable def heightWords {m r} (B : Mat m (r+1)) :=
  max (gramAllowance m (gramWords B)) (max (2*sumLimit (r+1) (gramWords B)+1) (heightFuelWords B))

noncomputable def heightSteps {m r} (B : Mat m (r+1)) :=
  let H := sumLimit (r+1) (gramWords B)
  heightFrontSteps m (r+1) (gramWords B) + ((7+(85+60*H)*(r+1))+(6+(87+99*H)))

/-- The declared numeric parameter covers the incoming descriptor bits
even when there are no matrix rows to constrain a stride or base. -/
noncomputable def heightBudget {m r} (B : Mat m (r+1)) (cp descBits : ℕ) : Budget :=
  let T := Gram.limit cp m (r+1)
  ⟨heightSteps B,T,heightWords B + max T.size descBits⟩

theorem heightIn {m r p s cp : ℕ} (B : Mat m (r+1)) (descBits : ℕ) (hi : 257<cp)
    (sep : ∀ (i : Fin m) (j : Fin (r+1)),p+i.val*s+2*j.val+1<cp) :
    FragmentIn code (writes ∪ work cp m (r+1))
      (fun v => BasisAt B p s v ∧ v arena.val=(cp:ℤ) ∧ Literals v ∧ SavedWidths descBits v)
      (fun u => Literals u ∧ Rational.Pair u square.val (gsSq B (Fin.last r)) ∧ u fuel.val=(layerFuel B : ℤ))
      (heightBudget B cp descBits) := by
  apply runWithSpec (fun v h => by
    obtain ⟨u,ph,fr,_,out⟩ := Height.path B p s cp v h.1 h.2.1 hi sep h.2.2.1
    exact ⟨u,ph,fr,out⟩)
  rintro w fit v ⟨mat,ptr,lit,saved⟩
  let d := r+1
  let T := Gram.limit cp m d
  let X := (heightBudget B cp descBits).width
  let H := sumLimit d (gramWords B)
  have room : T ≤ w.hi := fit.1
  have wide : X ≤ (w.env 0).width := fit.2
  have spec : X = max (gramAllowance m (gramWords B)) (max (2*H+1) (heightFuelWords B)) + max T.size descBits := rfl
  have gw : (gramBudget cp B).width ≤ X := by change gramAllowance m (gramWords B)+T.size ≤ X; omega
  have pos : 257<Gram.baseS cp m d := by simp only [Gram.baseS,Gram.baseG]; omega
  have layout : 257≤T ∧ Gram.baseS cp m d+2*d ≤ T := by
    dsimp [T,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ports : SavedWidths X v := fun i mem => (saved i mem).trans (by omega)
  obtain ⟨b,k,front,frontFee⟩ := heightFrontRun B v mat ptr hi sep lit ports gw w room wide
  obtain ⟨b',ref,_,park,lb,_,cols,ptrS,table⟩ := gram_setup B p s cp v mat ptr hi sep lit
  obtain rfl : b=b' := ref.memory front
  obtain ⟨c,j,sum,fee,bc,total,last⟩ := heightSumIn B (gramWords B) (gram_widths B).sq pos layout.2
    (by omega : T.size≤X) (by change 2*H+1≤X; omega) w ⟨room,wide⟩ b ⟨ptrS,cols,lb,table⟩
  have lc := local_literals (bc.mono (by decide : sumRegs⊆locals 206)) lb
  have parkedC := park.keep bc (by decide)
  obtain ⟨e,back⟩ := restoreRun (layout.1.trans room) wide ports parkedC lc
  obtain ⟨e',sr,ce,_⟩ := restore_path v c parkedC lc
  obtain rfl : e=e' := sr.memory back
  have le := local_literals (ce.mono (by decide : restoreRegs⊆locals 169)) lc
  obtain ⟨u,l,fuelRun,fuelFee,_⟩ := heightFuelIn B w ⟨layout.1.trans room,(by omega : heightFuelWords B≤X).trans wide⟩ e
    ⟨le,keepPair ce (by decide) (by decide) total,keepPair ce (by decide) (by decide) last⟩
  have fin := appendSteps (xs := [restore]) (ys := fuelParts) (back.seq (Steps.skip _ _)) fuelRun
  have mid := appendSteps (xs := sumParts) (ys := [restore]++fuelParts) sum fin
  refine ⟨u,_,appendSteps (xs := gramParts) (ys := sumParts++([restore]++fuelParts)) front mid,?_⟩
  change k≤heightFrontSteps m d (gramWords B) at frontFee
  change j≤7+(85+60*H)*d at fee
  change l≤87+99*H at fuelFee
  change k+(j+((6+0)+l)) ≤ heightFrontSteps m d (gramWords B)+((7+(85+60*H)*d)+(6+(87+99*H)))
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
