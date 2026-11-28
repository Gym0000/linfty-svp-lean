import LinftySVP.Layered.Impl.ReduceBasis.MVHeightRootDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightSum

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26
open scoped BigOperators

def sumLimit (d g : ℕ) := 1+d*(g+1)

theorem sum_count {m r p : ℕ} (B : Mat m (r+1)) (v : Memory) (hi : 257<p)
    (ptr : v 166=(p : ℤ)) (dim : v rank.val=((r+1 : ℕ) : ℤ)) (lit : Literals v)
    (squares : ∀ j : Fin (r+1), Rational.Pair v (p+2*j.val) (gsSq B j))
    (g : ℕ) (bounded : ∀ j, Rational.Width (gsSq B j) g) :
    Executed.count (seqs sumParts) v ≤ 7+(85+60*sumLimit (r+1) g)*(r+1) := by
  let H := sumLimit (r+1) g
  let W := (sumRegs.erase 116).erase 117
  let body := seqs [getQ square 166 116,qbin .add sumSq sumSq square]
  let I (i : ℕ) (a : Memory) := SameOutside sumRegs v a ∧ Rational.Pair a 204 (qsum (gsSq B) i)
  have sub : W⊆sumRegs := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 116 117) a b) (h : I k a) : I k b :=
    ⟨h.1.trans (f.mono (by decide)),keepPair f (by decide) (by decide) h.2⟩
  have step (i : Fin (r+1)) (a : Memory) (h : I i.val a) (ix : a 116=(i.val : ℤ))
      (_ : a 117=((r+1-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ c, Physical body a c ∧ SameOutside W a c ∧ I (i.val+1) c ∧ Executed.count body a≤80+60*H := by
    have la := local_literals (h.1.mono (by decide : sumRegs⊆locals 206)) lit
    have value := keepPair (h.1.mono (by decide : sumRegs⊆locals 206)) (outside_data (by decide) (by omega))
      (outside_data (by decide) (by omega)) (squares i)
    obtain ⟨b,load,ab,q⟩ := getQ_path square 166 116 a p i.val (gsSq B i) (by decide) (by decide) (by decide)
      ((h.1 _ (by decide)).trans ptr) ix la.2.1 (Or.inr ⟨hi,value⟩)
    have lb := local_literals (ab.mono (by decide : pairWrites square⊆locals 206)) la
    have acc := keepPair ab (by decide) (by decide) h.2
    obtain ⟨c,plus,bc,val⟩ := qbin_path .add sumSq sumSq square b (qsum (gsSq B) i.val) (gsSq B i)
      lb acc q (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have gap : g≤H := by dsimp [H,sumLimit]; rw [Nat.succ_mul]; omega
    have w := width_mono (width_sum _ bounded i.val i.isLt.le) (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) 1)
    have pc := qbin_count .add sumSq sumSq square b _ _ H w (width_mono (bounded i) gap) lb acc q
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have lc := Executed.straight_bound load (k := 6) (by rfl)
    have ac : SameOutside W a c := (ab.mono (by decide)).trans (bc.mono (by decide))
    refine ⟨c,load.seq (plus.seq (Physical.skip _)),ac,⟨h.1.trans (ac.mono sub),qsum_next (gsSq B) i ▸ val⟩,?_⟩
    change Executed.count (.seq (getQ square 166 116) (.seq (qbin .add sumSq sumSq square) .skip)) a ≤ _
    rw [Executed.seq load (plus.seq (Physical.skip _)),Executed.seq plus (Physical.skip _),Executed.skip]; omega
  obtain ⟨start,fr,q⟩ := zeroPair sumSq v (by decide)
  have sf := fr.mono (show ({sumSq.val,sumSq.val+1} : Finset ℕ)⊆sumRegs by decide)
  have init : I 0 _ := ⟨sf,by simpa [sumSq] using q⟩
  have l := local_literals (sf.mono (by decide : sumRegs⊆locals 206)) lit
  have num := (sf rank.val (by decide)).trans dim
  obtain ⟨b,run,_,_,cap⟩ := Executed.times_const_path (i := 116) (k := 117) (len := rank) (t := body) (80+60*H)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) stable step _ init num l.1 l.2.1
  change Executed.count (.seq (block (qset sumSq 0)) (.seq (times 116 117 rank body) .skip)) v ≤ _
  rw [Executed.seq start (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,
    Executed.block _ v (by simp [qset,Named.Op.lower])]
  change 2+(_+0) ≤ 7+(85+60*H)*(r+1)
  simpa only [show 5+(80+60*H)=85+60*H by omega, Nat.add_zero,show 7=2+5 by rfl, Nat.add_assoc] using Nat.add_le_add_left cap 2

private theorem inv_width {x : ℚ} {w : ℕ} (h : Rational.Width x w) : Rational.Width x⁻¹ (2*w) := by
  have eq := Preprocessing.encRat_inv_length x
  simp only [Preprocessing.Encoding.encRat_length] at eq
  obtain ⟨hn,hd⟩ := h
  change x.num.natAbs.size≤w at hn; change x.den.size≤w at hd
  exact ⟨by change x⁻¹.num.natAbs.size≤2*w; omega,by change x⁻¹.den.size≤2*w; omega⟩

private theorem ceil_size_le (q : ℚ) : (⌈q⌉₊).size≤bits q.num := by
  exact Nat.size_le_size (Nat.ceil_le.mpr (rat_le_num_natAbs q))

theorem fuel_count {m r} (B : Mat m (r+1)) (v : Memory) (lit : Literals v)
    (sum : Rational.Pair v 204 (∑ j,gsSq B j)) (last : Rational.Pair v 202 (gsSq B (Fin.last r)))
    (g : ℕ) (bounded : ∀ j, Rational.Width (gsSq B j) g) :
    Executed.count (seqs fuelParts) v ≤ 87+99*sumLimit (r+1) g := by
  let H := sumLimit (r+1) g
  let q := (∑ j,gsSq B j)/gsSq B (Fin.last r)
  have gh : g≤H := by dsimp [H,sumLimit]; rw [Nat.succ_mul]; omega
  have ws : Rational.Width (∑ j,gsSq B j) H := by
    simpa only [qsum_full,H,sumLimit] using width_sum _ bounded (r+1) le_rfl
  have wl := width_mono (bounded (Fin.last r)) gh
  have ratio : Rational.Width q (H+2*H) := by
    dsimp only [q]; rw [div_eq_mul_inv]; exact width_times ws (inv_width wl)
  have size := (ceil_size_le q).trans ratio.num
  have nonneg (j : Fin (r+1)) : 0≤gsSq B j := by unfold gsSq normSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0≤q := div_nonneg (Finset.sum_nonneg fun j _ => nonneg j) (nonneg _)
  obtain ⟨a,quot,va,qv⟩ := qbin_path .div 112 sumSq square v _ _ lit sum last
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have qc := qbin_count .div 112 sumSq square v _ _ H ws wl lit sum last
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let os : Ops := [.sub 114 zero 112,.ediv 114 114 113,.sub 114 zero 114]
  let b := evalBlock os a
  have ceil := Physical.blockRun os a (by simp [os,Named.Op.lower])
  have ab := evalBlock_frame (d := ({114} : Finset ℕ)) (m := a) (ops := os) (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have pre : SameOutside (locals 115) v b := (va.mono (by decide)).trans (ab.mono (by decide))
  have la := local_literals (va.mono (by decide : insert 112 (insert 113 (locals 44))⊆locals 115)) lit
  have words : Rational.Pair a 112 q := qv
  have den : a 113=(q.den : ℤ) := words.den
  have nat : b 114=(⌈q⌉₊ : ℤ) := by
    have hx := Int.ceil_nonneg pos
    rw [←Int.ceil_toNat,Int.toNat_of_nonneg hx,Rat.ceil_def']
    simp [b,os,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,la.1,words.num,den]
  have lb := local_literals pre lit
  obtain ⟨c,root,_,_⟩ := sqrt_path ⌈q⌉₊ b nat lb
  have rc := sqrt_count ⌈q⌉₊ b nat lb
  let add : Ops := [inc fuel,inc fuel,inc fuel]
  have stop := Physical.blockRun add c (by simp [add,inc,Named.Op.lower])
  let fin := stop.seq (Physical.skip _)
  change Executed.count (.seq (qbin .div 112 sumSq square) (.seq (block os) (.seq (isqrt 114 fuel) (.seq (block add) .skip)))) v ≤ _
  rw [Executed.seq quot (ceil.seq (root.seq fin)),Executed.seq ceil (root.seq fin),Executed.seq root fin,
    Executed.seq stop (Physical.skip _),Executed.skip,Executed.block os a (by simp [os,Named.Op.lower]),
    Executed.block add c (by simp [add,inc,Named.Op.lower])]
  change Executed.count (qbin .div 112 sumSq square) v+(3+(Executed.count (isqrt 114 fuel) b+(3+0))) ≤87+99*H
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
