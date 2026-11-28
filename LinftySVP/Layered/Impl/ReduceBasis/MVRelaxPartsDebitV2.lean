import LinftySVP.Layered.Impl.ReduceBasis.MVVectorTransformDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxBody
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

theorem zwidth_add {d} (x y : Coeff d) : zwidth (x+y) ≤ zwidth x+zwidth y := by
  have each (i : Fin d) : ((x+y) i).natAbs.size+1 ≤ ((x i).natAbs.size+1)+((y i).natAbs.size+1) := by
    have h := Random.bits_add_le (x i) (y i) (Nat.le_add_right (bits (x i)) (bits (y i))) (Nat.le_add_left ..)
    change (x i+y i).natAbs.size ≤ (x i).natAbs.size+(y i).natAbs.size+1 at h
    change (x i+y i).natAbs.size+1 ≤ _; omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  unfold zwidth; simp only [Finset.sum_add_distrib] at total ⊢; omega

namespace Relax
set_option maxRecDepth 12000

theorem trial_count {m d B t x y lo A p s tp xp yp dst tb a} (h : @Input m d B t x y lo A p s tp xp yp dst tb a)
    (K : ℕ) (wb : C5.width B≤K) (wt : pwidth t≤K) (wz : zwidth (x+y)≤K) :
    Executed.count (seqs trialParts) a ≤ 17+25*d+scoreTime m d K := by
  have hi := h.placement.above
  obtain ⟨b,_,_,_,add,par,score,copy,⟨hb,values⟩,mat,_,_,_,_⟩ := trial_stages h
  let os := qmov q metric
  have addCost := addZ_count trial u v hi (by decide) h.dest h.prices.matrix.columns h.prices.literals
  have kc := key_count (x+y) trial key dst b hi hb.dest hb.prices.matrix.columns hb.prices.literals values
  have sc := score_count B t (x+y) target trial mat (Or.inl (by decide)) (by decide) K wb wz (fun i => point_word t i wt)
  let fin := copy.seq (Physical.skip _)
  change Executed.count (.seq (addZ trial u v) (.seq (keyOf trial key) (.seq (scoreCode target trial) (.seq (block os) .skip)))) a ≤ _
  rw [Executed.seq add (par.seq (score.seq fin)),Executed.seq par (score.seq fin),Executed.seq score fin,
    Executed.seq copy (Physical.skip _),Executed.skip,Executed.block os _ (by simp [os,qmov,mov,Named.Op.lower]),kc]
  change _+(_+(_+(2+0)))≤_; omega

theorem bill_count {m d B t x y lo A p s tp xp yp dst tb a} (h : @Input m d B t x y lo A p s tp xp yp dst tb a) :
    Executed.count (seqs billParts) a ≤ 15+SlideMemory.vectorFee d (zwidth x)+SlideMemory.vectorFee d (zwidth y) := by
  obtain ⟨b,wu,ab,xw⟩ := coeffWidth_path u 140 xp x a (by decide) (by decide) (by decide) (by decide)
    h.prices.literals h.prices.matrix.columns h.leftPtr h.left
  have toScratch {W : Finset ℕ} (le : W⊆registers) : W⊆scratch dst d := le.trans Finset.subset_union_left
  have hb := h.keep (ab.mono (toScratch (by decide)))
  obtain ⟨c,wv,bc,yw⟩ := coeffWidth_path v 141 yp y b (by decide) (by decide) (by decide) (by decide)
    hb.prices.literals hb.prices.matrix.columns hb.rightPtr hb.right
  have xc := coeffWidth_count u 140 xp x a (by decide) (by decide) (by decide) (by decide)
    h.prices.literals h.prices.matrix.columns h.leftPtr h.left
  have yc := coeffWidth_count v 141 yp y b (by decide) (by decide) (by decide) (by decide)
    hb.prices.literals hb.prices.matrix.columns hb.rightPtr hb.right
  let tail := seqs [block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,.add widthArg widthArg oldWidth],charge]
  obtain ⟨_,last,cost⟩ := straight_count (t := tail) (n := 15) rfl c
  change Executed.count (.seq (coeffWidth u 140) (.seq (coeffWidth v 141) tail)) a ≤ _
  rw [Executed.seq wu (wv.seq last),Executed.seq wv last]; omega

private theorem store_count {d} (z : Coeff d) (A : Table d) (j : Fin A.size) (dp tb : ℕ) (a : Memory)
    (dst : a slot.val=(Slots.atIndex tb d j.val : ℤ)) (src : a trial.val=(dp : ℤ))
    (high : 257<dp) (sep : dp+d≤tb) (vec : CoeffAt a dp z) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    Executed.count store a ≤ 7+11*d := by
  let k := Slots.atIndex tb d j.val
  have low : tb≤k := Nat.le_add_right ..
  have kh : 257<k := by omega
  obtain ⟨_,c,_,tag,first,copy,cdst,csrc,rankC,lc,_,_,_⟩ :=
    store_stages z dp k a dst src high (sep.trans low) vec dim lit
  have wc := copyZ_count old trial (k+1) dp c (by omega) (Or.inr high) (by decide) (by decide) cdst csrc rankC lc
  change Executed.count (.seq (op (.store slot two)) (.seq (op (.add old slot one)) (.seq (copyZ old trial) .skip))) a ≤ _
  rw [Executed.seq tag (first.seq (copy.seq (Physical.skip _))),Executed.seq first (copy.seq (Physical.skip _)),
    Executed.seq copy (Physical.skip _),Executed.skip,Executed.atom _ _ (by simp [Named.Op.lower]),Executed.atom _ _ (by simp [Named.Op.lower])]; omega

theorem commit_count {m d B t x y bound A p s tp xp yp dp tb a} (h : @Input m d B t x y bound A p s tp xp yp dp tb a)
    (z : Coeff d) (vec : CoeffAt a dp z) (decision : Decision B t (C5.score B t z) A tb (C5.parity z) a)
    (value : Rational.Pair a 188 (C5.score B t z)) : Executed.count commitCode a ≤ 14+11*d := by
  let j := C5.parity z
  let qv := C5.score B t z
  by_cases ok : eligible B t qv A j=true
  · have on : 0 < a improve.val := by rw [decision.improves]; change 0 < (if eligible B t qv A j then (1 : ℤ) else 0); simp [ok]
    have inside : j<A.size := by
      by_contra hn
      simp [eligible,hn] at ok
    let k : Fin A.size := ⟨j,inside⟩
    let os : Ops := [.mul addr q (lo+1),.mul aux lo (q+1),.sub flag aux addr]
    let c := evalBlock os a
    obtain ⟨less,cmp,fr⟩ := qlt_path (a := q) (b := lo) value h.lower (by decide) (by decide) (by decide) (by decide)
    have hc := h.keep (fr.mono ((show ({47,48,49} : Finset ℕ)⊆registers by decide).trans Finset.subset_union_left))
    have cmpC := Executed.straight_bound cmp (k := 3) rfl
    by_cases found : 0<c flag.val
    · let br := Physical.yes (r := flag) (b := store) found (Physical.skip c)
      change Executed.count (.ifPos improve (.seq (block os) (.ifPos flag .skip store)) .skip) a ≤ _
      rw [Executed.yes on (cmp.seq br),Executed.seq cmp br,Executed.yes found (Physical.skip c),Executed.skip]; omega
    · have vv := vec.keep (by decide : 256≤257) (fr.mono (by decide))
      have ptr := (fr _ (by decide : slot.val∉({47,48,49} : Finset ℕ))).trans (decision.location inside)
      obtain ⟨b,write,_,_⟩ := store_path z A k dp tb c hc.cells ptr hc.dest hc.placement.above hc.placement.table vv hc.prices.matrix.columns hc.prices.literals
      have sc := store_count z A k dp tb c ptr hc.dest hc.placement.above hc.placement.table vv hc.prices.matrix.columns hc.prices.literals
      let br := Physical.no (r := flag) (a := (.skip : Text)) found write
      change Executed.count (.ifPos improve (.seq (block os) (.ifPos flag .skip store)) .skip) a ≤ _
      rw [Executed.yes on (cmp.seq br),Executed.seq cmp br,Executed.no found write]; omega
  · have off : ¬0<a improve.val := by rw [decision.improves]; change ¬0 < (if eligible B t qv A j then (1 : ℤ) else 0); simp [ok]
    change Executed.count (.ifPos improve _ .skip) a ≤ _
    rw [Executed.no off (Physical.skip _),Executed.skip]; omega

end Relax
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
