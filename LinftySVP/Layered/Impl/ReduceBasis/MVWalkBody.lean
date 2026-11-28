import LinftySVP.Layered.Impl.ReduceBasis.MVWalkLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def savedRegs : Finset ℕ := {176,177,180}
def bodyRegs := iterationRegs ∪ savedRegs
def bodyWrites (m d zp xp : ℕ) := bodyRegs ∪ (words zp d ∪ words xp (2*m))

theorem body_reg {m d zp xp a b} (hi : 257<zp) (dis : zp+d≤xp) (fr : SameOutside (bodyWrites m d zp xp) a b)
    (r : R) (live : r.val∉bodyRegs) : b r.val=a r.val := fr _ (by
  have := r.isLt; simp [bodyWrites,words,live]; omega)

theorem body_path {m d B t V p s tp vp zp xp a} (input : @Face.Input m d B t V p s tp vp a)
    (layout : Arrangement B V p s tp vp zp xp) (n f : ℕ) (z : Coeff d) (cp : a current.val=(zp : ℤ))
    (rp : a residual.val=(xp : ℤ)) (scaleEntry : a scale.val=(n : ℤ)) (fuelEntry : a fuel.val=(f : ℤ))
    (vec : CoeffAt a zp z) (ops pk : ℕ) (cash : Ledger a ops pk) :
    let r := C5.walk B V t n f z
    ∃ u, Physical body a u ∧ SameOutside (bodyWrites m d zp xp) a u ∧ CoeffAt u zp r.out ∧
      Ledger u (ops+r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp u := by
  intro r
  let os : Ops := [mov originalT target,mov savedWidth wt,mov remaining fuel]
  let b := evalBlock os a
  obtain ⟨st, ab⟩ := Physical.blockFrame os a savedRegs
  have raw : Face.Raw B t V p s tp vp a := ⟨input.matrix,input.point,input.pointPtr,input.listPtr,input.listLen,input.above,input.vecs⟩
  have b0 := raw.keep ab (by decide) (by decide)
  have ptr : a 165=(tp : ℤ) := input.pointPtr
  have width : a 153=(pwidth t : ℤ) := input.pointWidth
  have fuel : a 175=(f : ℤ) := fuelEntry
  have fr : Frame B t V p s tp vp zp xp n b := by
    refine ⟨layout,b0.matrix,b0.point,b0.vecs,b0.above,?_,?_,b0.listPtr,b0.listLen,(ab _ (by decide)).trans cp,
      (ab _ (by decide)).trans rp,(ab _ (by decide)).trans input.basisWidth,(ab _ (by decide)).trans scaleEntry,
      local_literals (ab.mono (by decide : savedRegs⊆locals 181)) input.literals⟩ <;>
      simp [b,os,originalT,target,savedWidth,wt,remaining,Walk.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
        Finsupp.update_apply,input.literals.1,ptr,width]
  have rem : b remaining.val=(f : ℤ) := by
    simp [b,os,originalT,savedWidth,remaining,Walk.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      input.literals.1,fuel]
  have bvec := vec.bank ab (by decide)
  have bCash := cash.keep ab (by decide) (by decide)
  let loop := Named.Stmt.ifPos remaining (.whilePos remaining iteration) (op (inc ledger))
  have loopRun : ∃ c, Physical loop b c ∧ SameOutside (iterationWrites m d zp xp) b c ∧
      CoeffAt c zp r.out ∧ Ledger c (ops+r.localOps) (max pk r.peak) := by
    cases f with
    | succ k =>
      obtain ⟨c,run,bc,_,q,out⟩ := loop_path fr k z bvec ops pk rem bCash
      exact ⟨c,Physical.yes (r := remaining) (by rw [rem]; positivity) run,bc,q,out⟩
    | zero =>
      have off : ¬0 < b remaining.val := by rw [rem]; decide
      let op' := inc ledger
      let c := (op'.lower bank 0).eval b false
      have bump := Physical.instruction op' b (by simp [op',inc,Named.Op.lower])
      have reset : SameOutside {216,ctl} b (c.update ctl 1) :=
        ((SameOutside.refl _ _).update (by decide : 216∈({216,ctl} : Finset ℕ)) _).update (by decide) 1
      have o : b 216=(ops : ℤ) := bCash.1
      refine ⟨_,Physical.no (r := remaining) off bump,reset.mono ((show ({216,ctl} : Finset ℕ)⊆iterationRegs by decide).trans Finset.subset_union_left),
        bvec.bank reset (by decide),?_,?_⟩
      · simp [r,C5.walk,C5.paid,c,op',inc,ledger,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,fr.literals.2.1,o]
      · simpa [r,C5.walk,C5.paid] using (reset peak.val (by decide)).trans bCash.2
  obtain ⟨c,run,bc,q,out⟩ := loopRun
  have hc := fr.keep bc
  let restore : Ops := [mov target originalT,mov wt savedWidth]
  let u := evalBlock restore c
  obtain ⟨back, cu⟩ := Physical.blockFrame restore c {153,165}
  let D := bodyWrites m d zp xp
  have ac : SameOutside D a c := (ab.mono (Finset.subset_union_right.trans Finset.subset_union_left)).trans
    (bc.mono (Finset.union_subset_union Finset.subset_union_left (by rfl)))
  have fU := hc.keep (cu.mono ((show ({153,165} : Finset ℕ)⊆iterationRegs by decide).trans Finset.subset_union_left))
  have orig : c 176=(tp : ℤ) := hc.homeT
  have ow : c 180=(pwidth t : ℤ) := hc.homeWidth
  refine ⟨_,st.seq (run.seq (back.seq (Physical.skip _))),ac.trans (cu.mono ((show ({153,165} : Finset ℕ)⊆bodyRegs by decide).trans Finset.subset_union_left)),
    q.bank cu (by decide),out.keep cu (by decide) (by decide),fU.matrix,fU.point,?_,fU.facetPtr,fU.listLen,fU.aboveV,fU.vecs,
    fU.widthB,?_,fU.literals⟩ <;>
    simp [u,restore,mov,zero,target,wt,originalT,savedWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,orig,ow,hc.literals.1]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
