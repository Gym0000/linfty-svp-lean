import LinftySVP.Layered.Impl.ReduceBasis.TopFillDenominator
import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumeBits
import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumeProduct
import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumePrepare
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeArrayV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern SlideVolume FasterSVP.GDD26
open private C5.denominator_le_bits from LinftySVP.Layered.Proofs.C5.Cost

theorem volumeTailB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (q : ℕ) (bound : q≤d) (ix : h 22=some (q : ℤ)) (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h)
    (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    SlideOracleV2.Admissible a.basis → Env T X (Gram.layout p m d hp bg) h → q≤T →
    (denominator a.basis).size≤X → (∀ i j, Rational.Width (a.basis i j) X) → 2*volumeWidth a.basis+1≤X →
    let l := Gram.layout p m d hp bg
    BPath T X code (l.store h a.grid) (l.store (outHeaders h a.basis q) (powered a (denominator a.basis) q).grid)
      (tailSteps a.basis q) := by
  intro rank E qT denWidth matrix wide l
  have vX : volumeWidth a.basis≤X := by omega
  have two : 2≤X := by unfold volumeWidth at wide; omega
  let D := denominator a.basis
  let P := prefixVolume D a.basis q
  let h₁ := Function.update h (31 : Port) (some (D : ℤ))
  let h₂ := Function.update h₁ (32 : Port) (some ((D : ℤ)*D))
  let h₃ := Function.update h₂ (45 : Port) (some P.num)
  let h₄ := Function.update h₃ (46 : Port) (some (bits P.num : ℤ))
  let g := powered a D q
  have mT : m≤T := by obtain ⟨n,eq,b⟩ := E.head 0 m (by decide) s.n; omega
  have dT : d≤T := by obtain ⟨n,eq,b⟩ := E.head 1 d (by decide) s.rank; omega
  have den := denominatorB hp bg s a fr fc E mT dT matrix denWidth
  have mul := arithB (T := T) (X := X) l a.grid [.mul 32 31 31] h₁ (by simp [defined,Arith.ready,h₁]) E.hT
    (by simpa [ArithWidths,ArithWords,h₁,D,addressBits,FasterSVP.RAM.bitsN] using denWidth)
  have mul' : BPath T X (ArrayKernel.arithmetic [.mul 32 31 31]) (l.store h₁ a.grid) (l.store h₂ a.grid) 1 := by
    simpa [h₂,h₁,result,Arith.update,Arith.val,Arith.dst] using mul
  let st := LLL.updatedStatic (LLL.updatedStatic s 31 (by decide) (D : ℤ)) 32 (by decide) ((D : ℤ)*D)
  have E' : Env T X l h₂ := (E.data 31 (by decide) D).data 32 (by decide) ((D:ℤ)*D)
  have vol := productB hp bg st a q bound (by simp [h₂,h₁,ix]) (by simp [h₂,D])
    (by simpa [count,h₂,h₁,Gram.Free,Gram.cols] using fc) sq rank.independent E' qT wide
  have pW := width_mono (SlideVolume.prefixWidth a.basis rank.independent bound) vX
  have read := readFieldB (a := g.grid) E' st.ratioAt (by decide) false 45 P rfl pW
  have raw : BPath T X (readField Gram.ratioCell false 45) (l.store h₂ g.grid) (l.store h₃ g.grid) 10 := read
  have countBits := bitsB l h₃ g.grid 45 46 P.num (by simp [h₃]) E.hT two pW.num
  have add := arithB (T := T) (X := X) l g.grid fuelOps h₄ (by
    simp [fuelOps,defined,Arith.ready,Arith.update,Arith.dst,h₄]) E.hT (by
    have self : (bits P.num).size≤bits P.num := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [fuelOps,ArithWidths,ArithWords,Arith.update,Arith.dst,h₄,Arith.val]
    exact ⟨by rw [bits_one]; omega,self.trans pW.num,by rw [bits_one]; omega⟩)
  have ret : result fuelOps h₄=outHeaders h a.basis q := by
    simp [fuelOps,result,Arith.update,Arith.dst,Arith.val,outHeaders,fuel,h₄,h₃,h₂,h₁,D,P,bits]
    rfl
  rw [ret] at add
  exact den.seq (mul'.seq (vol.seq (raw.seq (countBits.seq add))))

theorem volumeArrayB {p m d T X} (hp : 257<p) (bg : Store) (B : Mat m d) (k : ℕ)
    (ad : SlideOracleV2.Admissible B) (lim : Gram.limit p m d≤T) (kd : k≤d) (hX : T.size≤X)
    (wd : Widths m (SlideGramSize.gramWidth B) X) (vw : 2*volumeWidth B+1≤X) :
    let q := d-k
    let l := Gram.layout p m d hp bg
    BPath T X arrayCode (l.store (inputHeads p m d k) (Gram.Data.start B).grid)
      (l.store (outHeaders (heads p m d q) B q) (powered (Gram.stage B d) (denominator B) q).grid)
      (arraySteps B k) := by
  intro q l
  let h := heads p m d q
  let g := Gram.stage B d
  have room := lim
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at room
  have E := gramEnv (m := m) (d := d) (q := q) hp bg lim (by dsimp [q]; omega) hX
  have st : Gram.Static p m d h := by constructor <;> rfl
  have init := volumePrepareB l (Gram.Data.start B).grid p m d k hp lim kd hX
  have gw := SlideGramSize.gramOperands B ad.independent
  have table : Kern.BRow T X l h Gram.code (Gram.Data.start B).grid g.grid (gramSteps m d (SlideGramSize.gramWidth B)) := by
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    exact tableB E wd st B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ gw lim (by omega) (by omega)
  have db : (denominator B).size≤width B := Nat.size_le.mpr
    ((C5.denominator_le_bits B).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold C5.width; omega)))
  have vol : width B≤volumeWidth B := by unfold volumeWidth; omega
  have denWidth : (denominator B).size≤X := by omega
  have tail := volumeTailB hp bg st g q (Nat.sub_le ..) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (by intro j; simp [g,Gram.stage]) ad (Env.ofEnv E) (by dsimp [q]; omega) denWidth
    (fun i j => width_mono (gw.basis i j) wd.le) vw
  exact init.seq (table.seq tail)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
