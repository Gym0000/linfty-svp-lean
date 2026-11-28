import LinftySVP.Layered.Impl.ReduceBasis.SlideAskCommit
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryUniform

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open ArrayAudit (Words facts)

private theorem putWords {s : Words} {u : Memory} (hs : Represents (facts s) u) (p : ℕ) (xs : List ℤ)
    (data : ∀ i : Fin xs.length, u (p+i.val)=xs[i]) : Represents (facts (putAt s p xs)) u := by
  intro k z hit
  change (putAt s p xs)[k]?=some z at hit
  by_cases before : k<p
  · exact hs _ _ ((Plane.put_before _ _ _ before).symm.trans hit)
  by_cases after : p+xs.length ≤ k
  · exact hs _ _ ((Plane.put_after _ _ _ after).symm.trans hit)
  let i : Fin xs.length := ⟨k-p,by omega⟩
  have key : k=p+i.val := by dsimp [i]; omega
  rw [key,Plane.put_inside _ _ _ i.isLt] at hit
  exact key ▸ ((data i).trans (Option.some.inj hit))

private theorem basisWord {m d} (B : Mat m d) (i : Fin (2*(m*d))) :
    (basisData B)[i.val]?=some (SlideWire.word B i) := by
  let k := SlideWire.coords m d i
  have ix := SlideWire.number i
  have key : i.val=k.1.val*(d*2)+(k.2.1.val*2+k.2.2.val) := by
    change 2*(k.1.val*d+k.2.1.val)+k.2.2.val=i.val at ix; rw [←ix]; ring
  rw [key,Plane.basis_word]
  change (qs (B k.1 k.2.1))[k.2.2.val]?=some (if k.2.2.val=0 then _ else _)
  by_cases z : k.2.2.val=0
  · simp [qs,z]; rfl
  · have one : k.2.2.val=1 := by have := k.2.2.isLt; omega
    simp [qs,one]; rfl

def rankRegs (p m d : ℕ) := [reg 160 m,reg 161 d,reg 162 (2*d),reg 164 p,reg 165 0,reg 166 0,reg 167 0,reg 168 (p+2*m*d)]
def callRegs (rp dst p m d : ℕ) := [reg 3 rp,reg 4 dst,reg 5 p,reg 6 m,reg 7 d]

theorem ranked {m d} (B : Mat m d) (p : ℕ) {u : Memory} (h : SlideMemory.Known (rankRegs p m d++[SlideMemory.basis p B]) u) :
    Represents (facts (Rank.seed p B)) u := by
  simp only [rankRegs,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds,basis_holds] at h
  obtain ⟨m₀,d₀,s₀,p₀,z₁,z₂,z₃,top,words⟩ := h
  refine putWords ?_ p (basisData B) ?_
  · refine putWords ?_ 164 [p,0,0,0,p+2*m*d] ?_
    · refine putWords ?_ 160 [m,d,2*d] ?_
      · intro i z h; simp [facts] at h
      · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
  · intro i
    have ix : i.val<2*(m*d) := by
      calc i.val < (basisData B).length := i.isLt
           _ = 2*(m*d) := by rw [Plane.basis_length]; ring
    let j : Fin (2*(m*d)) := ⟨i.val,ix⟩
    have val : (basisData B)[i.val]'i.isLt=SlideWire.word B j :=
      Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans (basisWord B j))
    exact (words j).trans val.symm

def rawResult {m d} (o : Oracle) (B : Mat m d) (rp dst p : ℕ) :=
  let q := o B
  [reg 216 (C5.query o B).localOps,reg 217 (C5.query o B).peak,reg rp m,reg (rp+1) d,reg (rp+2) p,
    reg (rp+3) dst,reg (rp+4) q.work,coeff dst q.out]


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
