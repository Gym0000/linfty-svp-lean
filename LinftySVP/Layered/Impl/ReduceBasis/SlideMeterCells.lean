import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing

private theorem verifiedBlock (os : Ops) {D P Q}
    (det : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r)
    (budget : ∀ u v, P u → P v → blockBudget os u=blockBudget os v)
    (check : PhysicalRule (Layered.block os) D P Q) : SlideSteps.Fragment (Layered.block os) D P Q := by
  apply Fragment.uniformBlock os D P Q det budget
  intro u hu
  obtain ⟨v,phys,fr,out⟩ := check u hu
  let b := blockBudget os u
  exact phys.memory (Steps.block os (safeOfFit os u det b.window b.fits_window)) ▸ And.intro fr out

theorem matrixRead {m d} (A : Mat m d) (p : ℕ) (hp : 257<p) (i : Fin m) (j : Fin d) :
    Rule (MV.basisCell 63 58 61) (MV.pairWrites 63)
      [reg 164 p,reg 162 (2*d),reg 58 i.val,reg 61 j.val,reg 45 1,basis p A]
      [scalar 63 (A i j).num,scalar 64 (A i j).den] := by
  let a := p+i.val*(2*d)+2*j.val
  let q := A i j
  let P := Known [reg 164 p,reg 162 (2*d),reg 58 i.val,reg 61 j.val,reg 45 1,basis p A]
  have cell (u : Memory) (h : P u) : Rational.Pair u a q := by
    have w := SlideWire.toPairs _ _ _ h.2.2.2.2.2.1 i j
    rw [show a=p+2*(i.val*d+j.val) by dsimp [a]; ring]; exact w
  let os : Ops := [.mul addr 58 stride,.add aux 61 61,.add addr MV.basis addr,.add aux addr aux] ++ MV.qread 63 aux
  have addrInt : (p : ℤ)+i.val*(2*(d : ℤ))+(j.val+j.val)=(a : ℤ) := by dsimp [a]; ring
  have adr : (((p : ℤ)+i.val*(2*(d : ℤ)))+(j.val+j.val)).toNat=a := by rw [addrInt]; simp
  have last : ((((p : ℤ)+i.val*(2*(d : ℤ)))+(j.val+j.val))+1).toNat=a+1 := by rw [addrInt]; omega
  have high : 257<a := by dsimp [a]; omega
  apply verifiedBlock os (P := P) (det := by simp [os,MV.qread,Named.Op.lower])
  · intro u v hu hv
    have cu := cell u hu; have cv := cell v hv
    simp only [P,known_cons,known_nil,and_true,reg,scalar_holds] at hu hv
    obtain ⟨bp,st,ix,jy,oneU,_⟩ := hu
    obtain ⟨bp',st',ix',jy',oneV,_⟩ := hv
    have ne (r : ℕ) (h : r ≤ 64) : a≠r := by omega
    have ne' (r : ℕ) (h : r ≤ 64) : a+1≠r := by omega
    simp (disch := decide) [os,MV.qread,addr,aux,stride,MV.basis,one,blockBudget,atomBudget,Op.instruction,
      Op.eval,Named.Op.lower,bank,memoryAddresses,operands,Finsupp.update_apply,bp,st,ix,jy,oneU,bp',st',ix',jy',oneV,
      adr,last,ne,ne',cu.num,cu.den,cv.num,cv.den]
  · intro u h
    have w := cell u h
    simp only [P,known_cons,known_nil,and_true,reg,scalar_holds] at h
    obtain ⟨bp,st,ix,jy,oneU,_⟩ := h
    obtain ⟨v,run,fr,vq⟩ := MV.basisCell_path 63 58 61 u p (2*d) i.val j.val q
      (by decide) (by decide) (by decide) hp bp st ix jy oneU w
    exact ⟨v,run,fr,(scalar_holds ..).mpr vq.num,(scalar_holds ..).mpr vq.den,trivial⟩

theorem vectorRead {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (j : Fin d) :
    Rule (MV.getZ 63 170 61) {48,63} [reg 170 p,reg 61 j.val,coeff p z] [scalar 63 (z j)] := by
  have loc : ((p : ℤ)+j.val).toNat=p+j.val := by omega
  have ne : p+j.val≠48 := by omega
  apply Fragment.yes (x := (p : ℤ)) (by positivity) (fun _ h => (scalar_holds ..).mp h.1)
  apply Fragment.uniformBlock (os := [.add 48 170 61,.load 63 48]) (det := by simp [Named.Op.lower])
  · intro u v a b
    have ha := a.2.2.1 j; have hb := b.2.2.1 j
    change u (p+j.val)=z j at ha; change v (p+j.val)=z j at hb
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at a b
    simp [blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
      Finsupp.update_apply,a.1,b.1,a.2.1,b.2.1,loc,ne,ha,hb]
  · intro u a
    have val := a.2.2.1 j
    change u (p+j.val)=z j at val
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at a ⊢
    exact ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),by
      simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,a.1,a.2.1,loc,ne,val]⟩

def matrixAdd : Ops := [.add 65 65 66,.add 65 65 65,.add 152 152 65,.add 152 152 67]
def vectorAdd : Ops := [.add 139 139 65,inc 139]

theorem matrixDigits (q : ℚ) (c : ℤ) :
    Rule (Layered.block matrixAdd) {65,152}
      [reg 65 q.num.natAbs.size,reg 66 q.den.size,scalar 152 c,reg 67 3] [scalar 152 (c+cellBill q)] := by
  apply Fragment.uniformBlock (det := by simp [matrixAdd,Named.Op.lower])
  · intro u v h g; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h g
    simp [matrixAdd,blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
      Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2,g.1,g.2.1,g.2.2.1,g.2.2.2]
  · intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h ⊢
    refine ⟨evalBlock_frame (by simp [matrixAdd,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [matrixAdd,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2,
      cellBill,Encoding.encRat_length]; ring

theorem vectorDigit (z c : ℤ) : Rule (Layered.block vectorAdd) {139} [reg 65 z.natAbs.size,scalar 139 c,reg 45 1]
    [scalar 139 (c+(z.natAbs.size : ℕ)+1)] := by
  apply Fragment.uniformBlock (det := by simp [vectorAdd,inc,Named.Op.lower])
  · intro u v h g; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h g
    simp [vectorAdd,inc,one,blockBudget,atomBudget,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
      Finsupp.update_apply,h.1,h.2.1,h.2.2,g.1,g.2.1,g.2.2]
  · intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h ⊢
    exact ⟨evalBlock_frame (by simp [vectorAdd,inc,writesIn,Named.Op.lower,bank,Op.writeAddress]),by
      simp [vectorAdd,inc,one,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1,h.2.1,h.2.2]⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
