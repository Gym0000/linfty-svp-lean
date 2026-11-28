import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows
import LinftySVP.Layered.Impl.ReduceBasis.MVHeight
import LinftySVP.Layered.Impl.ReduceBasis.MVRoot

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 4000

def sumParts := [block (qset sumSq 0),times 116 117 rank (seqs [getQ square 166 116,qbin .add sumSq sumSq square])]
def sumRegs : Finset ℕ := locals 50 ∪ {116,117,202,203,204,205}

theorem sum_path {m r} (B : Mat m (r+1)) (p : ℕ) (v : Memory) (hi : 257<p)
    (ptr : v 166=(p : ℤ)) (d : v rank.val=((r+1 : ℕ) : ℤ)) (lit : Literals v)
    (squares : ∀ j : Fin (r+1), Rational.Pair v (p+2*j.val) (gsSq B j)) :
    ∃ u, Physical (seqs sumParts) v u ∧ SameOutside sumRegs v u ∧
      Rational.Pair u 204 (∑ j,gsSq B j) ∧ Rational.Pair u 202 (gsSq B (Fin.last r)) := by
  let W := (sumRegs.erase 116).erase 117
  let I (k : ℕ) (a : Memory) := SameOutside sumRegs v a ∧ Rational.Pair a 204 (qsum (gsSq B) k) ∧
    ∀ j : Fin (r+1), k=j.val+1 → Rational.Pair a 202 (gsSq B j)
  have ctr : cursors 116 117⊆sumRegs := by decide
  have sub : W⊆sumRegs := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 116 117) a b) (h : I k a) : I k b :=
    ⟨h.1.trans (f.mono ctr),keepPair f (by decide) (by decide) h.2.1,fun j hj => keepPair f (by decide) (by decide) (h.2.2 j hj)⟩
  have step (i : Fin (r+1)) (a : Memory) (h : I i.val a) (ix : a 116=(i.val : ℤ))
      (_ : a 117=((r+1-i.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical (seqs [getQ square 166 116,qbin .add sumSq sumSq square]) a b ∧
        SameOutside W a b ∧ I (i.val+1) b := by
    have la := local_literals (h.1.mono (by decide : sumRegs⊆locals 206)) lit
    have value := keepPair (h.1.mono (by decide : sumRegs⊆locals 206)) (outside_data (by decide) (by omega))
      (outside_data (by decide) (by omega)) (squares i)
    obtain ⟨b,load,ab,q⟩ := getQ_path square 166 116 a p i.val (gsSq B i) (by decide) (by decide) (by decide)
      ((h.1 _ (by decide)).trans ptr) ix la.2.1 (Or.inr ⟨hi,value⟩)
    have accum := keepPair ab (by decide) (by decide) h.2.1
    obtain ⟨c,plus,bc,val⟩ := qbinAt .add sumSq sumSq square
      (local_literals (ab.mono (by decide : pairWrites square⊆locals 206)) la) accum q
    have ac : SameOutside W a c := (ab.mono (by decide)).trans (bc.mono (by decide))
    refine ⟨c,load.seq (plus.seq (Physical.skip _)),ac,h.1.trans (ac.mono sub),qsum_next (gsSq B) i ▸ val,?_⟩
    intro j eq
    obtain rfl : j=i := Fin.ext (by omega)
    exact keepPair bc (by decide) (by decide) q
  obtain ⟨start,fr,q⟩ := zeroPair sumSq v (by decide)
  have sf := fr.mono (show ({sumSq.val,sumSq.val+1} : Finset ℕ)⊆sumRegs by decide)
  have init : I 0 _ := ⟨sf,by simpa [sumSq] using q,by intro j h; omega⟩
  have l := local_literals (sf.mono (by decide : sumRegs⊆locals 206)) lit
  obtain ⟨u,exec,_,out⟩ := times_path 116 117 rank _ (r+1) I W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) stable step _ init ((sf _ (by decide)).trans d) l.1 l.2.1
  exact ⟨_,start.seq (exec.seq (Physical.skip _)),out.1,by simpa using out.2.1,out.2.2 (Fin.last r) rfl⟩

def fuelParts : List Text := [qbin .div 112 sumSq square,block [.sub 114 zero 112,.ediv 114 114 113,.sub 114 zero 114],
  isqrt 114 fuel,block [inc fuel,inc fuel,inc fuel]]
def fuelRegs : Finset ℕ := locals 115 ∪ {230}

theorem fuel_path {m r} (B : Mat m (r+1)) (v : Memory) (lit : Literals v)
    (sum : Rational.Pair v 204 (∑ j,gsSq B j)) (last : Rational.Pair v 202 (gsSq B (Fin.last r))) :
    ∃ b, Physical (seqs fuelParts) v b ∧ SameOutside fuelRegs v b ∧ b fuel.val=(C5.layerFuel B : ℤ) := by
  let q := (∑ j,gsSq B j)/gsSq B (Fin.last r)
  have nonneg (j : Fin (r+1)) : 0≤gsSq B j := by unfold gsSq normSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0≤q := div_nonneg (Finset.sum_nonneg fun j _ => nonneg j) (nonneg _)
  obtain ⟨a,quotient,va,data⟩ := qbinAt .div 112 sumSq square lit sum last
  have words : Rational.Pair a 112 q := data
  let os : Ops := [.sub 114 zero 112,.ediv 114 114 113,.sub 114 zero 114]
  let b := evalBlock os a
  obtain ⟨ceil, ab⟩ := Physical.blockFrame os a {114}
  have pre : SameOutside (locals 115) v b := (va.mono (by decide)).trans (ab.mono (by decide))
  have la := local_literals (va.mono (by decide : insert 112 (insert 113 (locals 44))⊆locals 115)) lit
  have nat : b 114=(⌈q⌉₊ : ℤ) := by
    have hx := Int.ceil_nonneg pos
    rw [← Int.ceil_toNat,Int.toNat_of_nonneg hx,Rat.ceil_def']
    simp [b,os,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,la.1,words.num,words.den]
  obtain ⟨c,root,bc,value⟩ := sqrt_path ⌈q⌉₊ b nat (local_literals pre lit)
  let add : Ops := [inc fuel,inc fuel,inc fuel]
  obtain ⟨stop, endF⟩ := Physical.blockFrame add c {230}
  have vc : SameOutside fuelRegs v c := (pre.mono (by decide)).trans (bc.mono (by decide))
  have lv := (vc 45 (by decide)).trans lit.2.1
  change c 230=(Nat.sqrt ⌈q⌉₊ : ℤ) at value
  refine ⟨_,quotient.seq (ceil.seq (root.seq (stop.seq (Physical.skip _)))),vc.trans (endF.mono (by decide)),?_⟩
  simp [add,fuel,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lv,value,C5.layerFuel,q]; ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
