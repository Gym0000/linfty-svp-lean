import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLPotentialV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFuelFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 Kern SlideArrayCost LLL Preprocessing FasterSVP.GDD26
def fuelFee {m d} (B : Mat m d) := SlideVolume.denSteps m d+(1+(potentialFee d (potentialWidth B)+
    (10+((13+5*bits (lllPotential (denominator B) B).num)+4))))

theorem fuelPaid {p m d h T X} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    FullColRank a.basis → Env T X (Gram.layout p m d hp bg) h → d≤T → denominator a.basis≤T →
    denominator a.basis*denominator a.basis≤T → 2*potentialWidth a.basis+1≤X →
    let l := Gram.layout p m d hp bg
    let g := work a (denominator a.basis) d
    Within fuelCode (l.store h a.grid) (l.store (fuelHeaders h a.basis) g.grid) (fuelFee a.basis) := by
  intro full E dT dt ddT wide l g
  let D := denominator a.basis
  let P := lllPotential D a.basis
  let h₁ := Function.update h (31 : Port) (some (D : ℤ))
  let h₂ := Function.update h₁ (32 : Port) (some ((D : ℤ)*D))
  let h₃ := Function.update h₂ (45 : Port) (some P.num)
  let h₄ := Function.update h₃ (46 : Port) (some (bits P.num : ℤ))
  have den := SlideVolume.denominatorPaid hp bg s a fr fc
  obtain ⟨q⟩ := arithPath l a.grid [.mul 32 31 31] h₁ (by simp [defined,Arith.ready,h₁])
  have sqD : Path (ArrayKernel.arithmetic [.mul 32 31 31]) (l.store h₁ a.grid) (l.store h₂ a.grid) := by
    simpa [h₂,h₁,result,Arith.update,Arith.val,Arith.dst] using q
  have st := updatedStatic (updatedStatic s 31 (by decide) (D : ℤ)) 32 (by decide) ((D : ℤ)*D)
  have E' : Env T X l h₂ := by
    dsimp only [h₂,h₁]; rw [←Nat.cast_mul]; exact (E.set 31 D dt).set 32 (D*D) ddT
  obtain ⟨pot,priced⟩ := potentialB hp bg st a full (by simp [h₂,D]) (by simpa [h₂,h₁,Gram.Free,Gram.cols] using fc) sq E' dT wide
  let get := readFieldPath (l := l) (h := h₂) (a := g.grid) st.productAt false 45 P
    (show g.product=some P by simp [g,work,P,D])
  have raw : Path (readField Gram.productCell false 45) (l.store h₂ g.grid) (l.store h₃ g.grid) := get
  have count := SlideVolume.bitsPaid l h₃ g.grid 45 46 P.num (by simp [h₃])
  have ok : defined fuelOps h₄ := by
    simp [fuelOps,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,h₄,Function.update_apply]
  obtain ⟨compute⟩ := arithPath l g.grid fuelOps h₄ ok
  have size : bits P.num=P.num.natAbs.size := rfl
  have eq : result fuelOps h₄=fuelHeaders h a.basis := by
    simp [fuelOps,result,Arith.update,Arith.val,Arith.dst,fuelHeaders,initialFuel,Function.update_idem,h₄,h₃,h₂,h₁,
      D,P,size,bits,mul_comm]
  rw [eq] at compute
  have square := Within.ofStraight ⟨sqD⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic [.mul 32 31 31])=some 1 from rfl)
  have take := Within.ofStraight ⟨raw⟩ (show SlideStraightCost.price (readField Gram.productCell false 45)=some 10 from rfl)
  have last := Within.ofStraight ⟨compute⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic fuelOps)=some 4 from rfl)
  exact den.seq (square.seq ((show Within potentialCore _ _ _ from ⟨pot,priced.steps⟩).seq (take.seq (count.seq last))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
