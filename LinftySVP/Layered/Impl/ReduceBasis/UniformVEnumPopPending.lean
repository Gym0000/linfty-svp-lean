import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMetric
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumSlots

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

private theorem selection {ι : Type*} {d} (a : ι → Memory) (old : Pop.Best d) (base n i p : ℕ) (q : ℚ)
    (sel : ∀ j, Pop.Selected (a j) old) (loc : ∀ j, Pop.Located base d n (a j))
    (val : ∀ j, Rational.Pair (a j) 108 q) (ptr : ∀ j, a j 151=(p : ℤ)) (ix : ∀ j, a j 148=(i : ℤ))
    (zero : ∀ j, a j 44=0) : ∃ b, Path Pop.selectCode a b := by
  cases old with
  | none =>
    obtain ⟨b,f⟩ := scalarPath Pop.take [(108,q.num),(109,q.den),(151,p),(148,i),(44,0)] a
      (by change (Scalar.check _ ([108,109,151,148,44] : List ℕ).toFinset).isSome=true; decide +kernel)
      (fun j => ⟨(val j).num,(val j).den,ptr j,ix j,zero j,trivial⟩)
    exact ⟨_,Path.no (r := Pop.winner) (t := qlt metric Pop.score Pop.take .skip) (z := 0) sel (by decide) f⟩
  | some v =>
    obtain ⟨l,prior,z⟩ := v
    exact scalarPath Pop.selectCode [(108,q.num),(109,q.den),(151,p),(148,i),(44,0),(144,prior.num),
      (145,prior.den),(146,((Slots.atIndex base d l+1 : ℕ) : ℤ))] a
      (by change (Scalar.check _ ([108,109,151,148,44,144,145,146] : List ℕ).toFinset).isSome=true; decide +kernel)
      (fun j => ⟨(val j).num,(val j).den,ptr j,ix j,zero j,(sel j).2.1.num,(sel j).2.1.den,
        popped_at (sel j) (loc j),trivial⟩)

theorem popPendingU {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (i slot p s tp tb n : ℕ)
    (hi : 257<slot) (r : Run (Pop.Best d)) :
    Fragment Pop.pending Pop.visitWrites
      (fun a => Prices B t p s tp a ∧ a 150=(slot : ℤ) ∧ a 148=(i : ℤ) ∧ CoeffAt a (slot+1) z ∧
        Pop.Selected a r.out ∧ MV.Ledger a r.localOps r.peak ∧ Pop.Located tb d n a)
      (fun b => Pop.Selected b (Pop.whenPending B t r i z).out ∧
        MV.Ledger b (Pop.whenPending B t r i z).localOps (Pop.whenPending B t r i z).peak) := by
  apply Path.fragment (fun a h => Pop.pending_path B t z i slot h.1 hi h.2.1 h.2.2.1 h.2.2.2.1 r
    h.2.2.2.2.1 h.2.2.2.2.2.1)
  intro a h
  let set := (Named.Op.add 151 150 one : I)
  have move : Fragment (op set) {151} (fun u => u 150=(slot : ℤ) ∧ u 45=1)
      (fun v => v 151=((slot+1 : ℕ) : ℤ)) := by
    apply SlideSwitch.atom (det := by simp [set,Named.Op.lower])
    · intro a b h g
      simp [set,one,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,g.1,h.2,g.2]
    · intro v h
      simp [set,one,Named.Op.lower,bank,Op.eval,h.1,h.2]
      exact (SameOutside.refl _ _).update (by simp) _
  obtain ⟨b,mv,ab,ptr⟩ := Path.run move a (fun j => ⟨(h j).2.1,(h j).1.literals.2.1⟩)
  have hb j := (h j).1.keep (ab j) (by decide) (by decide)
  have vec j := (h j).2.2.2.1.keep (by decide : 152≤257) ((ab j).mono (by decide : _⊆locals 152))
  obtain ⟨c,sc,bc,q⟩ := Path.run (scoreU B t z target 151 p s tp (slot+1) (by decide) (by decide)) b
    (fun j => ⟨(hb j).matrix,(hb j).point,vec j,(hb j).ptr,ptr j,(hb j).literals⟩)
  have hc j := (hb j).keep (bc j) (by decide) (by decide)
  obtain ⟨e,wd,ce,zv⟩ := Path.run (UniformPreparedPick.coeffWidthU 151 (by decide) (by decide) (slot+1) z) c
    (fun j => ⟨(hc j).literals,(hc j).matrix.columns,(bc j 151 (by decide)).trans (ptr j),(vec j).keep (by decide) (bc j)⟩)
  let E := locals 110 ∪ {139,151}
  have ae j : SameOutside E (a j) (e j) := (((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))).trans ((ce j).mono (by decide))
  have he j := (h j).1.keep (ae j) (by decide) (by decide)
  have old j := Pop.selected_keep ((h j).2.2.2.2.1) (ae j) (by decide) (by decide) (by decide) (by decide) (by decide)
  have loc j := (h j).2.2.2.2.2.2.keep (ae j) (by decide) (by decide)
  have money j := (h j).2.2.2.2.2.1.keep (ae j) (by decide) (by decide)
  let sum := block [.add widthArg wb wt,.add widthArg widthArg 139]
  let bill := seqs [sum,charge]
  obtain ⟨g,price⟩ := scalarPath bill [(152,width B),(153,pwidth t),(139,zwidth z),(44,0),(46,2),
      (216,r.localOps),(217,r.peak)] e
    (by change (Scalar.check _ ([152,153,139,44,46,216,217] : List ℕ).toFinset).isSome=true; decide +kernel)
    (fun j => ⟨(he j).basisWidth,(he j).pointWidth,zv j,(he j).literals.1,(he j).literals.2.2,
      (money j).1,(money j).2,trivial⟩)
  let W : Finset ℕ := {47,126,127,154,216,217,ctl}
  have eg j : SameOutside W (e j) (g j) := price.post
    (fun v => flat_path bill (W := W) (by decide +kernel) (e v)) j
  obtain ⟨u,choice⟩ := selection g r.out tb n i (slot+1) (C5.score B t z)
    (fun j => Pop.selected_keep (old j) (eg j) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun j => (loc j).keep (eg j) (by decide) (by decide))
    (fun j => keepPair (eg j) (by decide) (by decide) (keepPair (ce j) (by decide) (by decide) (q j)))
    (fun j => (eg j 151 (by decide)).trans ((ce j 151 (by decide)).trans ((bc j 151 (by decide)).trans (ptr j))))
    (fun j => (eg j 148 (by decide)).trans ((ae j 148 (by decide)).trans (h j).2.2.1))
    (fun j => (eg j 44 (by decide)).trans (he j).literals.1)
  have tail := Path.append (xs := [sum,charge]) (ys := [Pop.selectCode]) price (choice.seq (Path.skip _))
  exact ⟨_,mv.seq (sc.seq (wd.seq tail))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
