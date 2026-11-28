import LinftySVP.Layered.Impl.ReduceBasis.TopLayout
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameInputs
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (Words facts)

def listAt (u : Memory) (p : ℕ) (xs : List ℤ) := ∀ i : Fin xs.length, u (p+i.val)=xs[i.val]

theorem putList {s : Words} {p xs u} (src : Represents (facts s) u) (arr : listAt u p xs) :
    Represents (facts (putAt s p xs)) u := by
  intro i z h
  change (putAt s p xs)[i]?=some z at h
  by_cases low : i<p
  · rw [Plane.put_before _ _ _ low] at h; exact src _ _ h
  by_cases high : p+xs.length ≤ i
  · rw [Plane.put_after _ _ _ high] at h; exact src _ _ h
  let j : Fin xs.length := ⟨i-p,by omega⟩
  have eq : p+j.val=i := by dsimp [j]; omega
  rw [←eq,Plane.put_inside _ _ _ j.isLt] at h
  exact eq ▸ (arr j).trans (Option.some.inj h)

theorem basisList {m d} (B : Mat m d) {p u} (atB : SlideArray.Basis u p B) :
    listAt u p (basisData B) := by
  intro idx
  let k : Fin (2*(m*d)) := ⟨idx.val,by simpa [Plane.basis_length,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using idx.isLt⟩
  let c := SlideWire.coords m d k
  have numbered : 2*(c.1.val*d+c.2.1.val)+c.2.2.val=idx.val := SlideWire.number k
  have addr : c.1.val*(d*2)+(c.2.1.val*2+c.2.2.val)=idx.val := by
    rw [←numbered]; ring
  have data := Plane.basis_word B c.1 c.2.1 c.2.2
  rw [addr,List.getElem?_eq_getElem idx.isLt] at data
  have mem := atB c.1 c.2.1
  by_cases zero : c.2.2.val=0
  · rw [zero] at data numbered
    exact (congrArg u (by omega)).trans (mem.num.trans (Option.some.inj data).symm)
  · have one : c.2.2.val=1 := by have := c.2.2.isLt; omega
    rw [one] at data numbered
    exact (congrArg u (by omega)).trans (mem.den.trans (Option.some.inj data).symm)

private theorem emptyRep (u : Memory) : Represents (facts (∅ : Words)) u := by
  intro i z hit; simp [facts] at hit

theorem rankSeed {m d} (B : Mat m d) (p : ℕ) (u : Memory)
    (base : listAt u 160 [m,d,2*d]) (params : listAt u 164 [p,0,0,0,p+2*m*d])
    (data : SlideArray.Basis u p B) : Represents (facts (Rank.seed p B)) u :=
  putList (putList (putList (emptyRep u) base) params) (basisList B data)

/-- The full frame header and both history cursors are the values actually
staged by childCall. No cell in the fresh scratch or history is assumed. -/
def childFields {m d} (fp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (u : Memory) : Prop :=
  u 3=(fp : ℤ) ∧ listAt u fp (SlidePort.header fp a e) ∧
    listAt u (fp+14) (SlidePort.cursors fp a e)

private theorem commonSeed {m d} (fp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (u : Memory)
    (h : childFields fp a e u) (b : SlideArray.Basis u (SlidePort.basisBase fp) a.basis) :
    let f := putAt (putAt (∅ : Words) 3 [fp]) fp (SlidePort.header fp a e)
    Represents (facts (putAt (putAt f (fp+14) (SlidePort.cursors fp a e))
      (SlidePort.basisBase fp) (basisData a.basis))) u := by
  have reg : listAt u 3 [(fp : ℤ)] := by
    intro i; have z : i.val=0 := by have hi : i.val < 1 := i.isLt; omega
    simpa [z] using h.1
  exact putList (putList (putList (putList (emptyRep u) reg) h.2.1) h.2.2) (basisList _ b)

theorem shortSeed {m d} (fp : ℕ) (a : SlidePort.Args m d) (u : Memory)
    (h : childFields fp a .shortVia u) (b : SlideArray.Basis u (SlidePort.basisBase fp) a.basis) :
    Represents (facts (SlidePort.seed fp a .shortVia)) u :=
  commonSeed fp a .shortVia u h b

theorem installSeed {m d} (fp : ℕ) (a : SlidePort.Args m d) (u : Memory)
    (h : childFields fp a .install u) (b : SlideArray.Basis u (SlidePort.basisBase fp) a.basis)
    (coeff : ∀ i : Fin d, u (SlidePort.coeffBase fp m d+i.val)=a.coeff i) :
    Represents (facts (SlidePort.seed fp a .install)) u := by
  apply putList (commonSeed fp a .install u h b)
  intro i
  simpa [zs] using coeff ⟨i.val,(by simpa [zs] using i.isLt)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
