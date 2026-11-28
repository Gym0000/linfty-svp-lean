import LinftySVP.Layered.Impl.ReduceBasis.LLLPotential
import LinftySVP.Layered.Impl.ReduceBasis.LLLBitLength
import LinftySVP.Layered.Impl.ReduceBasis.LLLModel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5

def fuelOps : List Arith := [.lit 47 1,.lit 48 4,.add 30 46 47,.mul 30 30 48]
def fuelCode : Text := .seq denCode (.seq (ArrayKernel.arithmetic [.mul 32 31 31])
  (.seq potentialCore (.seq (readField Gram.productCell false 45)
    (.seq (LLLBits.code 45 46) (ArrayKernel.arithmetic fuelOps)))))

def fuelHeaders {m d} (h : Headers) (B : Mat m d) : Headers :=
  let D := (denominator B : ℤ)
  let P := lllPotential (denominator B) B
  let h₁ := Function.update (Function.update h 31 (some D)) 32 (some (D*D))
  let h₂ := Function.update (Function.update h₁ 45 (some P.num)) 46 (some (bits P.num : ℤ))
  Function.update (Function.update (Function.update h₂ 47 (some 1)) 48 (some 4)) 30 (some (initialFuel B : ℤ))

theorem fuelPath {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    let l := Gram.layout p m d hp bg
    let g := work a (denominator a.basis) d
    Nonempty (Path fuelCode (l.store h a.grid) (l.store (fuelHeaders h a.basis) g.grid)) := by
  intro l g
  let D := denominator a.basis
  let P := lllPotential D a.basis
  let h₁ := Function.update h (31 : Port) (some (D : ℤ))
  let h₂ := Function.update h₁ (32 : Port) (some ((D : ℤ)*D))
  let h₃ := Function.update h₂ (45 : Port) (some P.num)
  let h₄ := Function.update h₃ (46 : Port) (some (bits P.num : ℤ))
  obtain ⟨den⟩ := denominatorPath hp bg s a fr fc
  obtain ⟨q⟩ := arithPath l a.grid [.mul 32 31 31] h₁ (by simp [defined,Arith.ready,h₁])
  have sqD : Path (ArrayKernel.arithmetic [.mul 32 31 31]) (l.store h₁ a.grid) (l.store h₂ a.grid) := by
    simpa [h₂,h₁,result,Arith.update,Arith.val,Arith.dst] using q
  have st := updatedStatic (updatedStatic s 31 (by decide) (D : ℤ)) 32 (by decide) ((D : ℤ)*D)
  obtain ⟨pot⟩ := potentialPath hp bg st a D (by simp [h₂]) (by simpa [h₂,h₁,Gram.Free,Gram.cols] using fc) sq
  let get := readFieldPath (l := l) (h := h₂) (a := g.grid) st.productAt false 45 P
    (show g.product=some P by simp [g,work,P,D])
  have raw : Path (readField Gram.productCell false 45) (l.store h₂ g.grid) (l.store h₃ g.grid) := get
  obtain ⟨count⟩ := LLLBits.path l h₃ g.grid 45 46 P.num (by simp [h₃])
  have ok : defined fuelOps h₄ := by
    simp [fuelOps,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,h₄,Function.update_apply]
  obtain ⟨compute⟩ := arithPath l g.grid fuelOps h₄ ok
  have size : bits P.num=P.num.natAbs.size := rfl
  have eq : result fuelOps h₄=fuelHeaders h a.basis := by
    simp [fuelOps,result,Arith.update,Arith.val,Arith.dst,fuelHeaders,initialFuel,Function.update_idem,h₄,h₃,h₂,h₁,
      D,P,size,bits,mul_comm]
  rw [eq] at compute
  exact ⟨den.seq (sqD.seq (pot.seq (raw.seq (count.seq compute))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
