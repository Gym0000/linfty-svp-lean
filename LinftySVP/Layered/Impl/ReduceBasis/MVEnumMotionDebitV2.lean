import LinftySVP.Layered.Impl.ReduceBasis.MVKeyAndMarkDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerThresholdDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumExtract
import LinftySVP.Layered.Impl.ReduceBasis.MVCollectCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26

theorem seed_count {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (z : Coeff d) (vec : CoeffAt a zp z) :
    Executed.count seedCurrent a ≤ 20+20*d := by
  let k := Slots.atIndex tb d (C5.parity z)
  let os : Ops := [.store 192 two,.add 190 192 one]
  have hi := h.layout.above
  have sep := h.layout.residual
  have cap := h.ordered
  have low : tb≤k := Nat.le_add_right ..
  obtain ⟨_,c,e,_,parity,loc,set,copy,dest,srcE,rankE,litE,_,_,_⟩ := seed_stages h z vec
  have cc := copyZ_count 190 current (k+1) zp e (by omega) (Or.inr hi) (by decide) (by decide)
    dest srcE rankE litE
  have values : ∀ i : Fin d, a (zp+i.val)=z i := vec.elim (fun q => by omega) And.right
  have kn := key_count z current 191 zp a hi h.currentPtr h.input.matrix.columns h.input.literals values
  have lc := Executed.straight_bound loc (k := 3) (by rfl)
  let tail := copy.seq (Physical.skip _)
  change Executed.count (.seq (keyOf current 191) (.seq (Slots.entry 192 191) (.seq (block os) (.seq (copyZ 190 current) .skip)))) a ≤ _
  rw [Executed.seq parity (loc.seq (set.seq tail)),Executed.seq loc (set.seq tail),Executed.seq set tail,Executed.seq copy (Physical.skip _),
    Executed.skip,Executed.block os c (by simp [os,Named.Op.lower]),kn]
  change _+(_+(2+(_+0))) ≤ _; omega

theorem extract_count_stages {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (old : Slots.At A tb a) (j : Fin A.size) (q : ℚ) (z : Coeff d)
    (selected : Pop.Selected a (some (j.val,q,z))) (located : Pop.Located tb d n a)
    (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    ∃ b, Physical (seqs settleParts) a b ∧ Slots.At (A.setIfInBounds j.val (some (z,false))) tb b ∧
      CoeffAt b zp z ∧ b Relax.u.val=(zp : ℤ) ∧ Rational.Pair b 182 q ∧
      Frame B t V p s tp vp zp dp tb n b ∧ Ledger b ops pk ∧
      Executed.count extract a ≤ 15+11*d+Executed.count neighbors b := by
  obtain ⟨b,c,_,settle,visit,tick,⟨hb,tab,cur,zpReg,score,bill⟩,_,_,_,_,_⟩ :=
    extract_stages h A cap old j q z selected located k ops pk left cash
  have tc := Executed.straight_bound tick (k := 5) rfl
  let last := visit.seq (Physical.skip _)
  let prefixPath := Physical.append (xs := settleParts) (ys := [neighbors]) settle last
  have sc := settle_count h selected located
  refine ⟨b,settle,tab,cur,zpReg,score,hb,bill,?_⟩
  change Executed.count (seqs ((settleParts++[neighbors])++countFee remaining)) a ≤ _
  rw [Executed.append_count (xs := settleParts++[neighbors]) (ys := countFee remaining) prefixPath tick,
    Executed.append_single_count (xs := settleParts) settle visit]
  omega


end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV FasterSVP.GDD26

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
