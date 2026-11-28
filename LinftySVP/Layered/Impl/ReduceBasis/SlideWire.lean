import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlidePort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideWire
open Algorithm Structured Kit ArrayKernel C5 MV
open private Gram.index_lt Gram.index_inj from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

/-- Numbering dense words gives an actual coordinate and a numerator/denominator
selector, also for rectangular matrices. There are no indices in an empty plane. -/
def coords (m d : ℕ) (n : Fin (2*(m*d))) : Fin m × Fin d × Fin 2 :=
  have pos : 0 < d := by
    by_contra h
    have zero : d=0 := by omega
    have bound := n.isLt
    simp [zero] at bound
  have slot : n.val/2 < m*d := by omega
  (⟨n.val/2/d,(Nat.div_lt_iff_lt_mul pos).mpr slot⟩,⟨n.val/2%d,Nat.mod_lt _ pos⟩,⟨n.val%2,by omega⟩)

theorem number {m d} (n : Fin (2*(m*d))) :
    2*((coords m d n).1.val*d+(coords m d n).2.1.val)+(coords m d n).2.2.val = n.val := by
  change 2*(n.val/2/d*d+n.val/2%d)+n.val%2=n.val
  rw [Nat.mul_comm (n.val/2/d) d,Nat.add_comm (d*(n.val/2/d)),Nat.mod_add_div (n.val/2) d]
  omega

def word {m d} (A : Mat m d) (n : Fin (2*(m*d))) : ℤ :=
  let (i,j,b) := coords m d n
  if b.val=0 then (A i j).num else (A i j).den

theorem fromPairs {m d} (A : Mat m d) (p : ℕ) (u : Memory) (pairs : SlideArray.Basis u p A) :
    SlideInstall.Data (word A) p u := by
  intro n
  let k := coords m d n
  have eq : 2*(k.1.val*d+k.2.1.val)+k.2.2.val=n.val := number n
  have b := pairs k.1 k.2.1
  change u (p+n.val)=(if k.2.2.val=0 then _ else _)
  by_cases zero : k.2.2.val=0
  · rw [ite_eq_left zero]
    exact (congrArg u (by omega)).trans b.num
  · rw [ite_eq_right zero]; have one : k.2.2.val=1 := by have := k.2.2.isLt; omega
    exact (congrArg u (by omega)).trans b.den

theorem toPairs {m d} (A : Mat m d) (p : ℕ) (u : Memory) (data : SlideInstall.Data (word A) p u) :
    SlideArray.Basis u p A := by
  intro i j
  let indexOf (b : Fin 2) : Fin (2*(m*d)) := ⟨2*(i.val*d+j.val)+b.val,by
    have := Gram.index_lt i j; have := b.isLt; omega⟩
  have coordsAt (b : Fin 2) : coords m d (indexOf b)=(i,j,b) := by
    have h := number (indexOf b)
    let k := coords m d (indexOf b)
    change 2*(k.1.val*d+k.2.1.val)+k.2.2.val=2*(i.val*d+j.val)+b.val at h
    have e : k.1.val*d+k.2.1.val=i.val*d+j.val := by have := k.2.2.isLt; have := b.isLt; omega
    have pair := Gram.index_inj e
    have bit : k.2.2=b := Fin.ext (by omega)
    exact Prod.ext pair.1 (Prod.ext pair.2 bit)
  have read (b : Fin 2) : u (p+2*(i.val*d+j.val)+b.val)=(if b.val=0 then (A i j).num else (A i j).den) := by
    have v := data (indexOf b)
    simp only [word,coordsAt b] at v
    simpa [indexOf,Nat.add_assoc] using v
  exact ⟨read 0,read 1⟩

def changeGrid {d} (U : Change d) : Mat d d := fun i j => (U j i : ℚ)

theorem rawTidy {p m d} (hp : 257 < p) (B : Mat m d) (U : Change d) :
    let inU := LLL.uBase p m d
    let model := C5.tidy B U
    SlideSteps.Fragment SlideTidy.code (LLL.owned p m d)
      (fun u => u 160=(m : ℤ) ∧ u 161=(d : ℤ) ∧ u 164=(p : ℤ) ∧
        SlideInstall.Data (word B) p u ∧ SlideInstall.Data (word (changeGrid U)) inU u)
      (fun v => SlideInstall.Data (word (changeGrid model.out)) inU v ∧
        v 216=(model.localOps : ℤ) ∧ v 217=(model.peak : ℤ)) := by
  intro inU model
  let f := SlideTidy.arrayPath hp B U
  let l := LLL.layout p m d hp (fun _ => none)
  let h := SlideTidy.outHeaders p m d (SlideTidy.costArg B U)
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u entry => ?_⟩
  obtain ⟨m₀,d₀,p₀,b,z⟩ := entry
  have V := toPairs (changeGrid U) inU u z
  have src := SlideArray.tidy hp B U u m₀ d₀ p₀ (toPairs B p u b) (fun i j => V j i)
  obtain ⟨v,k,st,bd,fr,out⟩ := returnFrame l (LLL.cover hp _) f w u fit src
  have result : SlideArray.Basis v inU (changeGrid model.out) := by
    intro i j
    have pair := l.known h (a := LLL.onlyU model.out) (k := .inr (.current j i)) (x := (model.out j i : ℚ)) rfl
    exact ⟨out _ _ pair.1,out _ _ pair.2⟩
  have ops : v 216=(arithmeticFee (SlideTidy.costArg B U) : ℤ) := out _ _ (l.port h (LLL.onlyU model.out) 56)
  have peak : v 217=(SlideTidy.costArg B U : ℤ) := out _ _ (l.port h (LLL.onlyU model.out) 57)
  refine ⟨v,k,st,bd,fr,fromPairs _ _ _ result,?_,?_⟩
  · simpa only [model,SlideTidy.model,C5.arithmetic] using ops
  · simpa only [model,SlideTidy.model,C5.arithmetic] using peak

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideWire
