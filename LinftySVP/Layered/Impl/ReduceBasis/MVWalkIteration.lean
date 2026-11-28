import LinftySVP.Layered.Impl.ReduceBasis.MVWalkUpdate

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def choice {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d) := C5.face B (t+position B z) V
def stepWidth {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (n : ℕ) (z : Coeff d) :=
  arg B (t+position B z) n z (choice B t V z).out.2
def fee {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (n : ℕ) (z : Coeff d) :=
  (choice B t V z).localOps+arithmeticFee (stepWidth B t V n z)
def peakAt {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (n : ℕ) (z : Coeff d) :=
  max (choice B t V z).peak (stepWidth B t V n z)
def testCode := qlt 142 Face.ratio again (op (.const remaining 0))

theorem iteration_path {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (vec : CoeffAt a zp z) (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ))
    (cash : Ledger a ops pk) :
    let r := choice B t V z
    let active := (n : ℚ)<r.out.1
    ∃ u, Physical iteration a u ∧ SameOutside (iterationWrites m d zp xp) a u ∧
      u remaining.val=((if active then k else 0 : ℕ) : ℤ) ∧
      CoeffAt u zp (if active then moved n z r.out.2 else z) ∧
      Ledger u (ops+fee B t V n z+(if active then lastFee k else 0)) (max pk (peakAt B t V n z)) := by
  intro r active
  let D := iterationWrites m d zp xp
  have hi := h.layout.above
  have hx := h.layout.residual
  obtain ⟨b,face,ab,source,zb,sel,borrow,bill⟩ := face_path h z vec ops pk cash
  have fw : faceWrites m xp⊆D := Finset.union_subset_union (by decide) Finset.subset_union_right
  have hb := h.keep (ab.mono fw)
  have bleft := (ab remaining.val (by simp [faceWrites,residualRegs,Face.writes,billWrites,locals,words,remaining,show ctl=256 from rfl]; omega)).trans left
  obtain ⟨c,budget,bc,sq,paid⟩ := bill_path hb (t+position B z) z r.out sel zb source.pointWidth _ _ bill
  have push {W : Finset ℕ} (s : W⊆iterationRegs) : W⊆D := s.trans Finset.subset_union_left
  have hc := hb.keep (bc.mono (push (by decide)))
  have selC := sel.keep bc (by decide) (by decide) (by decide) (by decide)
  have borC := borrow.keep bc (by decide)
  have vecC := zb.keep (by decide : 256≤257) (bc.mono (by decide))
  let os : Ops := [.mul addr 142 (Face.ratio+1),.mul aux Face.ratio 143,.sub flag aux addr]
  let e := evalBlock os c
  obtain ⟨compare,test,ce⟩ := qlt_path (a := 142) (b := Face.ratio) sq selC.ratioVal
    (by decide) (by decide) (by decide) (by decide)
  have he := hc.keep (ce.mono (push (by decide)))
  have sE := selC.keep ce (by decide) (by decide) (by decide) (by decide)
  have be := borC.keep ce (by decide)
  have zE := vecC.keep (by decide : 256≤257) (ce.mono (by decide))
  have cashE := paid.keep ce (by decide) (by decide)
  have remE := (ce remaining.val (by decide)).trans ((bc remaining.val (by decide)).trans bleft)
  have ae : SameOutside D a e := ((ab.mono fw).trans (bc.mono (push (by decide)))).trans (ce.mono (push (by decide)))
  have prefixPath := Physical.append (xs := faceParts) (ys := billParts) face budget
  have finish {u : Memory} (branch : Physical (.ifPos flag again (op (.const remaining 0))) e u) : Physical iteration a u :=
    Physical.append (xs := faceParts++billParts) (ys := [testCode]) prefixPath ((test.seq branch).seq (Physical.skip _))
  by_cases yes : active
  · obtain ⟨u,go,eu,rem,zU,bU⟩ := again_path he z r.out zE sE be k _ _ remE cashE
    have branch := Physical.yes (r := flag) (b := op (.const remaining 0)) (compare.mpr yes) go
    have narrow : updateWrites d zp⊆D := Finset.union_subset_union (by decide) Finset.subset_union_left
    refine ⟨u,finish branch,ae.trans (eu.mono narrow),by simpa [yes] using rem,by simpa [yes] using zU,?_⟩
    simpa [yes,fee,peakAt,stepWidth,r,choice,Nat.add_assoc,max_assoc] using bU
  · have off : ¬0 < e flag.val := fun pos => yes (compare.mp pos)
    let u := (e.update 177 0).update ctl 1
    have stop : Physical (op (.const remaining 0)) e (e.update 177 0) := Physical.instruction _ _ (by simp [Named.Op.lower])
    have branch := Physical.no (r := flag) (a := again) off stop
    have eu : SameOutside {177,ctl} e u := ((SameOutside.refl _ _).update (by decide : 177∈({177,ctl} : Finset ℕ)) 0).update (by decide) 1
    refine ⟨u,finish branch,ae.trans (eu.mono (push (by decide))),?_,?_,?_⟩
    · simp [u,remaining,Finsupp.update_apply,show ctl=256 from rfl,yes]
    · simpa [yes] using zE.keep (by decide : 256≤257) (eu.mono (by decide))
    · simpa [yes,fee,peakAt,stepWidth,r,choice,Nat.add_assoc,max_assoc] using cashE.keep eu (by decide) (by decide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
