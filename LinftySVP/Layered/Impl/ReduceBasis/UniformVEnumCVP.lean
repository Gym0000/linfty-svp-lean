import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumWalk
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumScale
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPWork

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

structure Level (d : ℕ) extends WalkCursor d where
  scale : ℕ

def descendLevel {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (x : Level d) : Level d :=
  let r := C5.walk B V t x.scale (2^d) x.z
  ⟨⟨x.left-1,r.out,x.ops+r.localOps,max x.pk r.peak⟩,x.scale/2⟩

private def tick : Ops := [.ediv Walk.scale Walk.scale two,dec CVP.levels]

private theorem tickU (n s : ℕ) : Fragment (block tick) {174,178}
    (fun a => a 178=(n : ℤ) ∧ a 174=(s : ℤ) ∧ a 45=1 ∧ a 46=2)
    (fun v => v 178=(n : ℤ)-1 ∧ v 174=((s/2 : ℕ) : ℤ)) := by
  apply Fragment.uniformBlock (det := by simp [tick,dec,Named.Op.lower])
  · intro a b h g
    simp [tick,dec,one,two,Walk.scale,CVP.levels,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.1,g.1,h.2.1,g.2.1,h.2.2.1,g.2.2.1,h.2.2.2,g.2.2.2]
  · intro a h
    refine ⟨evalBlock_frame (by simp [tick,dec,Walk.scale,CVP.levels,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [tick,dec,one,two,Walk.scale,CVP.levels,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h.1,h.2.1,h.2.2.1,h.2.2.2,Int.natCast_ediv]

def SweepInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp : ℕ)
    (l : Level d) (a : Memory) : Prop :=
  WalkInput B t V p s tp vp zp xp l.scale (2^d) l.z l.ops l.pk a ∧ a CVP.levels.val=(l.left : ℤ)

theorem SweepInput.reset {m d B t V p s tp vp zp xp l a}
    (h : @SweepInput m d B t V p s tp vp zp xp l a) : SweepInput B t V p s tp vp zp xp l (a.update ctl 1) := by
  have fr := SameOutside.update_singleton a ctl (1 : ℤ)
  exact ⟨⟨CVP.keep_input h.1.prices fr (by decide) (by decide), (fr _ (by decide)).trans h.1.currentPtr,
    (fr _ (by decide)).trans h.1.residualPtr, (fr _ (by decide)).trans h.1.scaleVal,
    (fr _ (by decide)).trans h.1.fuelVal, h.1.vector.bank fr (by decide),
    h.1.bill.keep fr (by decide) (by decide)⟩, (fr _ (by decide)).trans h.2⟩

theorem sweepU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp xp) (l : Level d) :
    let r := Dyadic.descend B V t l.left l.scale l.z
    Fragment CVP.sweep (CVP.sweepWrites m d zp xp) (SweepInput B t V p s tp vp zp xp l)
      (fun v => CoeffAt v zp r.out ∧ MV.Ledger v (l.ops+r.localOps) (max l.pk r.peak) ∧ Face.Input B t V p s tp vp v) := by
  intro r
  let P := SweepInput B t V p s tp vp zp xp
  let D := CVP.sweepWrites m d zp xp
  have step (x : Level d) (on : 0<x.left) :
      Fragment (seqs [Walk.body,block tick]) D (P x) (P (descendLevel B t V x)) := by
    apply Path.certify
    intro a h
    obtain ⟨b,walk,ab,out⟩ := Path.run (walkU B t V p s tp vp zp xp x.scale (2^d) x.z x.ops x.pk lay) a (fun j => (h j).1)
    have regs j (q : R) (free : q.val∉Walk.bodyRegs) := Walk.body_reg lay.above lay.residual (ab j) q free
    obtain ⟨c,down,bc,v⟩ := Path.run (tickU x.left x.scale) b
      (fun j => ⟨(regs j CVP.levels (by decide)).trans (h j).2,(regs j Walk.scale (by decide)).trans (h j).1.scaleVal,
        (out j).2.2.literals.2.1,(out j).2.2.literals.2.2⟩)
    have area : Walk.bodyWrites m d zp xp⊆D := Finset.union_subset_union Finset.subset_union_left (by rfl)
    have bk : ({174,178} : Finset ℕ)⊆D := (show {174,178}⊆CVP.sweepRegs by decide).trans Finset.subset_union_left
    refine ⟨_,walk.seq (down.seq (Path.skip _)),fun j => ((ab j).mono area).trans ((bc j).mono bk),?_⟩
    intro j
    refine ⟨⟨CVP.keep_input (out j).2.2 (bc j) (by decide) (by decide),
      (bc j _ (by decide)).trans ((regs j current (by decide)).trans (h j).1.currentPtr),
      (bc j _ (by decide)).trans ((regs j MV.residual (by decide)).trans (h j).1.residualPtr),
      (v j).2,(bc j _ (by decide)).trans ((regs j Walk.fuel (by decide)).trans (h j).1.fuelVal),
      (out j).1.bank (bc j) (by decide),(out j).2.1.keep (bc j) (by decide) (by decide)⟩,?_⟩
    change c j 178=((x.left-1 : ℕ) : ℤ)
    rw [(v j).1]; omega
  have body := whileRuns CVP.levels (seqs [Walk.body,block tick]) D P (fun x => x.left) (descendLevel B t V)
    (Finset.mem_union_left _ (by decide : ctl∈CVP.sweepRegs)) (fun _ _ h => h.2) (fun _ _ h => SweepInput.reset h)
    (fun x pos => by change x.left-1<x.left; omega) step l
  apply (Runs.fromFragment body).withSpec
  intro a h
  exact CVP.sweep_path h.1.prices lay l.z h.1.vector l.left l.scale l.ops l.pk h.2 h.1.scaleVal h.1.fuelVal
    h.1.currentPtr h.1.residualPtr h.1.bill

def CVPInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp ops pk : ℕ) (u : Memory) : Prop :=
  Face.Input B t V p s tp vp u ∧ u current.val=(zp : ℤ) ∧ u MV.residual.val=(xp : ℤ) ∧ MV.Ledger u ops pk

theorem cvpU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp ops pk : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp xp) :
    let r := C5.cvp B V t
    Fragment CVP.body (CVP.writes m d zp xp) (CVPInput B t V p s tp vp zp xp ops pk)
      (fun v => CoeffAt v zp r.out ∧ MV.Ledger v (ops+r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp v) := by
  intro r
  apply Path.fragment (fun _ h => CVP.body_path h.1 lay h.2.1 h.2.2.1 ops pk h.2.2.2)
  intro a h
  let f := C5.face B t V
  let k := (⌈f.out.1⌉₊).size
  obtain ⟨b,face,ab,sel⟩ := Path.run (faceU B t V p s tp vp ops pk) a (fun j => ⟨(h j).1,(h j).2.2.2⟩)
  have hb j := (h j).1.keep (ab j)
  obtain ⟨c,clear,bc,zero⟩ := Path.run (fillZeroU current zp d lay.above (by decide)) b
    (fun j => ⟨(ab j _ (by decide)).trans (h j).2.1,(hb j).matrix.columns,(hb j).literals⟩)
  have hc j := CVP.clear_input (hb j) lay (bc j)
  have reg j (r : R) (rh : 120≤r.val) := outside_cursor lay.above (bc j) r rh
  have pair j : Rational.Pair (c j) 132 f.out.1 :=
    ⟨(reg j 132 (by decide)).trans (sel j).1.ratioVal.num,(reg j 133 (by decide)).trans (sel j).1.ratioVal.den⟩
  obtain ⟨e,prep,ce,scale⟩ := Path.run (scaleU f.out.1 (Face.nonneg B t V) d) c
    (fun j => ⟨pair j,(hc j).matrix.columns,(hc j).literals⟩)
  let l : Level d := ⟨⟨k+1,0,ops+f.localOps,max pk f.peak⟩,2^k⟩
  obtain ⟨u,loop,_,_⟩ := Path.run (sweepU B t V p s tp vp zp xp lay l) e (fun j =>
    ⟨⟨CVP.keep_input (hc j) (ce j) (by decide) (by decide),
      (ce j _ (by decide)).trans ((reg j current (by decide)).trans ((ab j _ (by decide)).trans (h j).2.1)),
      (ce j _ (by decide)).trans ((reg j MV.residual (by decide)).trans ((ab j _ (by decide)).trans (h j).2.2.1)),
      (scale j).2.1,(scale j).2.2,(zero j).bank (ce j) (by decide),
      ⟨(ce j _ (by decide)).trans ((reg j ledger (by decide)).trans (sel j).2.1.1),
       (ce j _ (by decide)).trans ((reg j peak (by decide)).trans (sel j).2.1.2)⟩⟩,(scale j).1⟩)
  exact ⟨_,face.seq (clear.seq (Path.append (xs := CVP.scaleParts) (ys := [CVP.sweep]) prep (loop.seq (Path.skip _))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
