import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedScore
import LinftySVP.Layered.Impl.ReduceBasis.MVPickFold
import LinftySVP.Layered.Impl.ReduceBasis.SlideChargeMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterCells
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeasuredBits

/-! Uniform budget for the final selection `Pick.body`, with an explicit
finite range for the borrowed winner pointer. Each read is fixed by the
stored basis, the packed candidate list, the ledger and the current best
pair; the old winner address is handled by a finite maximum over the
candidate indices. Functional results come from the per-memory paths
through the unique deterministic return. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedPick
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore
open MV.Pick (Chosen prefer choose take chooseWrites action writes visitWrites scanned best winner candidate choose_path visit_path)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- Resources from one uniform path, frame and result from a per-memory rule;
both describe the same deterministic return. -/
theorem both {t : Text} {D E : Finset ℕ} {P Q R : Memory → Prop} (path : Fragment t D P R)
    (spec : SlideMemory.PhysicalRule t E P Q) : Fragment t E P (fun v => R v ∧ Q v) := by
  obtain ⟨b,go⟩ := path
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,j,s,le,_,r⟩ := go w fit u h
  obtain ⟨v',ph,fr,out⟩ := spec u h
  have eq := ph.memory s
  subst eq
  exact ⟨v,j,s,le,fr,r,out⟩

/-! ### Coefficient meter from an arbitrary source register -/

def CIn {d} (src : R) (p : ℕ) (z : Coeff d) (u : Memory) : Prop :=
  Literals u ∧ u 161=(d : ℤ) ∧ u src.val=(p : ℤ) ∧ CoeffAt u p z

theorem coeffWidthU {d} (src : R) (hs : 67 ≤ src.val) (h139 : src.val ≠ 139) (p : ℕ) (z : Coeff d) :
    Fragment (coeffWidth src 139) (insert 139 (locals 67)) (CIn src p z) (fun v => v 139=(zwidth z : ℤ)) := by
  by_cases hz : p=0 ∧ z=0 ∨ 257<p
  swap; · exact vacuous (fun u h => hz (h.2.2.2.imp id And.left))
  let area : Finset ℕ := insert 139 (locals 67)
  let cellArea : Finset ℕ := insert 139 (insert 63 (insert 65 (locals 50 ∪ integerScratch)))
  have out : src.val∉area := by have := src.isLt; simp [area,locals,show ctl=256 from rfl]; omega
  have keep {u v} (h : CIn src p z u) {E : Finset ℕ} (e : E⊆area) (fr : SameOutside E u v) : CIn src p z v := by
    have f := fr.mono e
    exact ⟨local_literals (f.mono (by decide : area⊆locals 140)) h.1,(f 161 (by decide)).trans h.2.1,
      (f _ out).trans h.2.2.1,h.2.2.2.keep (by decide : 140≤257) (f.mono (by decide))⟩
  have cellRun (j : Fin d) (c : ℤ) : Fragment (seqs [getZ 63 src 61,bitLength 63 65,block SlideMemory.vectorAdd]) cellArea
      (fun u => CIn src p z u ∧ u 139=c ∧ u 61=(j.val : ℤ)) (fun u => CIn src p z u ∧ u 139=c+(z j).natAbs.size+1) := by
    let P (u : Memory) := CIn src p z u ∧ u 139=c
    let Q (u : Memory) := P u ∧ u 63=z j
    let S (u : Memory) := P u ∧ u 65=((z j).natAbs.size : ℤ)
    have first : Fragment (getZ 63 src 61) cellArea (fun u => CIn src p z u ∧ u 139=c ∧ u 61=(j.val : ℤ)) Q := by
      apply SlideCount.retain (getZU 63 src 61 _ p j.val (z j) (fun u h => h.1.2.2.1) (fun u h => h.2.2)
        (coeff_cases j (fun u h => h.1.2.2.2) hz)) (by decide)
      intro u v h fr val
      exact ⟨⟨keep h.1 (by decide) fr,(fr 139 (by decide)).trans h.2.1⟩,val⟩
    have second : Fragment (bitLength 63 65) cellArea Q S := by
      have met := (SlideMemory.uniformPaid (SlideMeasure.bitMeter 63 65 (z j))).weaken
        (P' := Q) (fun _ h => ⟨h.1.1.1,h.2⟩) (fun _ => id)
      apply SlideCount.retain met (by decide : SlideMeasure.bitsWrites 65⊆cellArea)
      intro u v h fr val
      exact ⟨⟨keep h.1.1 (by decide) fr,(fr 139 (by decide)).trans h.1.2⟩,val⟩
    have last : Fragment (block SlideMemory.vectorAdd) cellArea S
        (fun u => CIn src p z u ∧ u 139=c+(z j).natAbs.size+1) := by
      have inc := (SlideMemory.vectorDigit (z j) c).weaken (P' := S) (by
        intro u h
        exact ⟨(SlideMemory.scalar_holds ..).mpr h.2,(SlideMemory.scalar_holds ..).mpr h.1.2,
          (SlideMemory.scalar_holds ..).mpr h.1.1.1.2.1,trivial⟩) (fun _ h => (SlideMemory.scalar_holds ..).mp h.1)
      apply SlideCount.retain inc (by decide : ({139} : Finset ℕ)⊆cellArea)
      intro u v h fr val
      exact ⟨keep h.1.1 (by decide) fr,val⟩
    exact first.seq (second.seq (last.seq (SlideSwitch.skip cellArea _)))
  let f (j : Fin d) : ℤ := (z j).natAbs.size+1
  let val (j : ℕ) : ℤ := 1+LLL.prefSum f j
  let I (j : ℕ) (u : Memory) := CIn src p z u ∧ u 139=val j
  have init : Fragment (op (.const 139 1)) area (CIn src p z) (I 0) := by
    apply SlideCount.retain (SlideSwitch.literal {139} 139 1 (by simp) (CIn src p z)) (by decide)
    intro u v h fr o
    exact ⟨keep h (by decide) fr,by simpa [val] using o⟩
  have loop := UniformSupport.times 61 62 rank _ d I cellArea (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro j a b fr h
      exact ⟨keep h.1 (by decide) fr,(fr 139 (by decide)).trans h.2⟩) (by
      intro j
      exact (cellRun j (val j.val)).weaken
        (fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩) (fun u h => ⟨h.1,by
          simpa [I,val,LLL.sum_step,f,add_assoc] using h.2⟩))
  have narrowed : Fragment (times 61 62 rank (seqs [getZ 63 src 61,bitLength 63 65,block SlideMemory.vectorAdd]))
      area (I 0) (I d) := by
    apply SlideCount.retain (loop.weaken (fun _ h => ⟨h,h.1.2.1,h.1.1.1,h.1.1.2.1⟩) (fun _ => id))
      (by decide : cursors 61 62∪cellArea⊆area)
    intro _ _ _ _ h; exact h
  exact (init.seq (narrowed.seq (SlideSwitch.skip area (I d)))).weaken (fun _ => id)
    (fun _ h => by simpa [val,f,zwidth] using h.2)

/-! ### Width argument and charge -/

theorem widthArgU (W c : ℕ) (P : Memory → Prop) (wbv : ∀ u, P u → u 152=(W : ℤ)) (cv : ∀ u, P u → u 139=(c : ℤ)) :
    Fragment (op (.add widthArg wb 139)) {154} P (fun v => v 154=((W+c : ℕ) : ℤ)) := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro a b ha hb
    simp [atomBudget,widthArg,wb,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,wbv a ha,wbv b hb,cv a ha,cv b hb]
  · intro u h
    refine ⟨by simpa [Named.Op.lower,bank,Op.eval,widthArg] using
      (SameOutside.refl ({154} : Finset ℕ) u).update (by decide : 154∈({154} : Finset ℕ)) (u wb.val+u 139),?_⟩
    simp [widthArg,wb,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wbv u h,cv u h]

theorem chargeU (n ops pk : ℕ) (P : Memory → Prop) (arg : ∀ u, P u → u 154=(n : ℤ))
    (cash : ∀ u, P u → Ledger u ops pk) (lit : ∀ u, P u → Literals u) :
    Fragment charge billWrites P (fun v => Ledger v (ops+arithmeticFee n) (max pk n)) := by
  apply SlideMemory.sameResult ((SlideMemory.chargeMeter n ops pk).weaken (P' := P) ?_ (fun _ h => h))
    (fun u h => charge_path u n ops pk (arg u h) (cash u h) (lit u h))
  intro u h
  have l := lit u h; have c := cash u h; have a := arg u h
  simp only [SlideMemory.literals,List.cons_append,List.nil_append,SlideMemory.known_cons,SlideMemory.known_nil,
    and_true,SlideMemory.reg,SlideMemory.scalar_holds]
  exact ⟨by simpa using l.1,by simpa using l.2.1,by simpa using l.2.2,a,c.1,c.2⟩

/-! ### Choice with a bounded winner -/

def Bounded (vp d n : ℕ) (u : Memory) : Prop := u 146=0 ∨ ∃ j<n, u 146=((vp+j*d : ℕ) : ℤ)

theorem Bounded.reset {vp d n u} (h : Bounded vp d n u) : Bounded vp d n (u.update ctl 1) := by
  simpa [Bounded,Finsupp.update_apply,show ctl=256 from rfl] using h

theorem takeU (c : ℕ) (q : ℚ) (P : Memory → Prop) (cand : ∀ u, P u → u 147=(c : ℤ))
    (val : ∀ u, P u → Rational.Pair u 108 q) (zero0 : ∀ u, P u → u 44=0) :
    Fragment take chooseWrites P (fun v => v 146=(c : ℤ)) := by
  apply Fragment.uniformBlock (os := qmov best metric ++ [mov winner candidate]) (det := by simp [qmov,mov,Named.Op.lower])
  · intro a b ha hb
    have qa := val a ha; have qb := val b hb
    simp [qmov,mov,zero,best,metric,winner,candidate,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,cand a ha,cand b hb,qa.num,qb.num,qa.den,qb.den,zero0 a ha,zero0 b hb]
  · intro u h
    refine ⟨evalBlock_frame (by simp [qmov,mov,chooseWrites,winner,candidate,best,metric,writesIn,Named.Op.lower,bank,
      Op.writeAddress]),?_⟩
    simp [qmov,mov,zero,best,metric,winner,candidate,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      cand u h,zero0 u h]

theorem qltU (q b : ℚ) (P : Memory → Prop) (val : ∀ u, P u → Rational.Pair u 108 q)
    (old : ∀ u, P u → Rational.Pair u 144 b) :
    Fragment (block [.mul addr metric (best+1),.mul aux best (metric+1),.sub flag aux addr]) {47,48,49} P
      (fun v => v 47=b.num*(q.den : ℤ)-q.num*(b.den : ℤ)) := by
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro u v hu hv
    have qu := val u hu; have qv := val v hv; have bu := old u hu; have bv := old v hv
    simp [best,metric,addr,aux,flag,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,qu.num,qu.den,qv.num,qv.den,bu.num,bu.den,bv.num,bv.den]
  · intro u h
    have qu := val u h; have bu := old u h
    refine ⟨evalBlock_frame (by simp [best,metric,addr,aux,flag,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [best,metric,addr,aux,flag,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,qu.num,qu.den,bu.num,bu.den]

theorem chooseU {d} (old : Pick.Acc d) (q : ℚ) (z : Coeff d) (vp n i : ℕ) (hi : i<n) (hvp : 257<vp)
    (P : Memory → Prop) (prior : ∀ u, P u → Chosen u old) (bnd : ∀ u, P u → Bounded vp d n u)
    (cand : ∀ u, P u → u 147=((vp+i*d : ℕ) : ℤ)) (val : ∀ u, P u → Rational.Pair u 108 q)
    (vec : ∀ u, P u → CoeffAt u (vp+i*d) z) (lit : ∀ u, P u → Literals u) :
    Fragment choose chooseWrites P (fun v => Bounded vp d n v ∧ Chosen v (prefer old q z)) := by
  refine both (D := chooseWrites) ?_ (fun u h => choose_path old (prior u h) (show 257<vp+i*d by omega) (cand u h) (val u h) (vec u h) (lit u h))
  have newB (v : Memory) (h : v 146=((vp+i*d : ℕ) : ℤ)) : Bounded vp d n v := Or.inr ⟨i,hi,h⟩
  cases old with
  | none =>
    apply Fragment.no (x := 0) (by decide) (fun u h => prior u h) (by decide) (fun _ h => h.reset)
    exact (takeU _ q P cand val (fun u h => (lit u h).1)).weaken (fun _ => id) newB
  | some x =>
    obtain ⟨b,z0⟩ := x
    let c := vp+i*d
    let F (j : ℕ) (u : Memory) := u 147=(c : ℤ) ∧ Rational.Pair u 108 q ∧ u 44=0 ∧ Rational.Pair u 144 b ∧
      u 146=((vp+j*d : ℕ) : ℤ)
    let x47 : ℤ := b.num*(q.den : ℤ)-q.num*(b.den : ℤ)
    have each (j : ℕ) (hj : j∈Finset.range n) : Fragment choose chooseWrites (F j) (Bounded vp d n) := by
      have jn := Finset.mem_range.mp hj
      let Q (u : Memory) := F j u ∧ u 47=x47
      have test : Fragment (block [.mul addr metric (best+1),.mul aux best (metric+1),.sub flag aux addr]) chooseWrites
          (F j) Q := by
        apply SlideCount.retain (qltU q b (F j) (fun u h => h.2.1) (fun u h => h.2.2.2.1)) (by decide)
        intro u v h fr out
        exact ⟨⟨(fr 147 (by decide)).trans h.1,keepPair fr (by decide) (by decide) h.2.1,(fr 44 (by decide)).trans h.2.2.1,
          keepPair fr (by decide) (by decide) h.2.2.2.1,(fr 146 (by decide)).trans h.2.2.2.2⟩,out⟩
      have branch : Fragment (.ifPos flag take .skip) chooseWrites Q (Bounded vp d n) := by
        by_cases better : 0<x47
        · apply Fragment.yes (x := x47) better (fun u h => h.2)
          exact (takeU c q Q (fun u h => h.1.1) (fun u h => h.1.2.1) (fun u h => h.1.2.2.1)).weaken (fun _ => id) newB
        · apply Fragment.no (x := x47) better (fun u h => h.2) (by decide) (fun _ h => h.reset)
          exact (SlideSwitch.skip chooseWrites Q).weaken (fun _ => id) (fun u h => Or.inr ⟨j,jn,h.1.2.2.2.2⟩)
      apply Fragment.yes (x := ((vp+j*d : ℕ) : ℤ)) (by have := hvp; omega) (fun u h => h.2.2.2.2)
      exact test.seq branch
    apply (UniformSupport.finite (Finset.range n) each).weaken _ (fun _ => id)
    intro u h
    obtain ⟨pb,sp,high,win,_⟩ := prior u h
    rcases bnd u h with zero|⟨j,jn,eq⟩
    · have w : u 146=(sp : ℤ) := win
      omega
    · exact ⟨j,Finset.mem_range.mpr jn,cand u h,val u h,(lit u h).1,pb,eq⟩

/-! ### One visit and the whole selection loop -/

structure PickIn {m d} (B : Mat m d) (V : List (Coeff d)) (p s vp : ℕ) (v : Memory) : Prop where
  basisAt : BasisAt B p s v
  wid : v 152=(width B : ℤ)
  lit : Literals v
  fac : v 166=(vp : ℤ)
  ct : v 167=(V.length : ℤ)
  vecs : ∀ j : Fin V.length, CoeffAt v (vp+j.val*d) V[j]

theorem PickIn.keep {m d B V p s vp a b} {D : Finset ℕ} (h : @PickIn m d B V p s vp a) (fr : SameOutside D a b)
    (bank : D⊆Face.bankArea) (regs : ∀ i∈({44,45,46,152,160,161,162,164,166,167} : Finset ℕ), i∉D) :
    PickIn B V p s vp b := by
  have high (i : ℕ) (hi : 257 < i) : i∉D := fun x => by have := bank x; simp [Face.bankArea] at this; omega
  refine ⟨h.basisAt.keepBank fr bank (fun i hi => regs i (by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢; omega)),(fr _ (regs _ (by decide))).trans h.wid,
    ⟨(fr _ (regs _ (by decide))).trans h.lit.1,(fr _ (regs _ (by decide))).trans h.lit.2.1,
      (fr _ (regs _ (by decide))).trans h.lit.2.2⟩,
    (fr _ (regs _ (by decide))).trans h.fac,(fr _ (regs _ (by decide))).trans h.ct,fun j => ?_⟩
  rcases h.vecs j with h0|⟨hi,vals⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hi,fun k => (fr _ (high _ (by omega))).trans (vals k)⟩

theorem keepK {m d B V p s vp} {acc : Pick.Acc d} {a b : Memory} {E : Finset ℕ}
    (h : @PickIn m d B V p s vp a ∧ Chosen a acc ∧ Bounded vp d V.length a) (fr : SameOutside E a b)
    (small : E⊆locals 256)
    (regs : ∀ j∈({44,45,46,144,145,146,152,160,161,162,164,166,167} : Finset ℕ), j∉E) :
    PickIn B V p s vp b ∧ Chosen b acc ∧ Bounded vp d V.length b := by
  refine ⟨h.1.keep fr (small.trans (by decide)) (fun j hj => regs j (by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢; omega)),
    h.2.1.keep fr small (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)),?_⟩
  rcases h.2.2 with e|⟨j,jn,e⟩
  · exact Or.inl ((fr 146 (regs _ (by decide))).trans e)
  · exact Or.inr ⟨j,jn,(fr 146 (regs _ (by decide))).trans e⟩

theorem stepU {m d} (B : Mat m d) (V : List (Coeff d)) (p s vp : ℕ) (hvp : 257<vp) (i : Fin V.length)
    (x : Run (Pick.Acc d)) :
    Fragment Pick.step visitWrites
      (fun u => (PickIn B V p s vp u ∧ Chosen u x.out ∧ Bounded vp d V.length u) ∧ Ledger u x.localOps x.peak ∧
        u 148=(i.val : ℤ))
      (fun v => Bounded vp d V.length v ∧ (Chosen v (x >>= fun a => action B a V[i]).out ∧
        Ledger v (x >>= fun a => action B a V[i]).localOps (x >>= fun a => action B a V[i]).peak)) := by
  let n := V.length
  let z := V[i]
  let c := vp+i.val*d
  let q := C5.score B 0 z
  let W := width B
  let Bk : Finset ℕ := Finset.Ico 10 257
  let K (u : Memory) := PickIn B V p s vp u ∧ Chosen u x.out ∧ Bounded vp d n u
  let P0 (u : Memory) := K u ∧ Ledger u x.localOps x.peak ∧ u 148=(i.val : ℤ)
  let P1 (u : Memory) := K u ∧ Ledger u x.localOps x.peak ∧ u 147=(c : ℤ)
  let P2 (u : Memory) := P1 u ∧ Rational.Pair u 108 q
  let P3 (u : Memory) := P2 u ∧ u 139=(zwidth z : ℤ)
  let P4 (u : Memory) := P2 u ∧ u 154=((W+zwidth z : ℕ) : ℤ)
  let P5 (u : Memory) := K u ∧ u 147=(c : ℤ) ∧ Rational.Pair u 108 q
  have r1 : Fragment (block [.mul aux 148 rank,.add candidate facets aux]) Bk P0 P1 := by
    have core : Fragment (block [.mul aux 148 rank,.add candidate facets aux]) {49,147} P0 (fun v => v 147=(c : ℤ)) := by
      apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
      · intro a b ha hb
        have da := ha.1.1.basisAt.columns; have db := hb.1.1.basisAt.columns
        change a 161=_ at da; change b 161=_ at db
        have fa := ha.1.1.fac; have fb := hb.1.1.fac
        simp [aux,rank,candidate,facets,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
          operands,Finsupp.update_apply,ha.2.2,hb.2.2,da,db,fa,fb]
      · intro u h
        have du := h.1.1.basisAt.columns; change u 161=_ at du
        refine ⟨evalBlock_frame (by simp [aux,candidate,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
        simp [c,aux,rank,candidate,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.2.2,du,h.1.1.fac]
    apply SlideCount.retain core (by decide)
    intro a b h fr out
    exact ⟨keepK h.1 fr (by decide) (by decide),h.2.1.keep fr (by decide) (by decide),out⟩
  have r2 : Fragment (scoreCode zero candidate) Bk P1 P2 := by
    apply SlideCount.retain ((originScoreU B z p s c candidate (by decide)).weaken (P' := P1)
      (fun u h => ⟨h.1.1.basisAt,h.1.1.vecs i,h.2.2,h.1.1.lit⟩) (fun _ => id)) (by decide)
    intro a b h fr out
    exact ⟨⟨keepK h.1 fr (by decide) (by decide),h.2.1.keep fr (by decide) (by decide),(fr 147 (by decide)).trans h.2.2⟩,out⟩
  have r3 : Fragment (coeffWidth candidate 139) Bk P2 P3 := by
    apply SlideCount.retain ((coeffWidthU candidate (by decide) (by decide) c z).weaken (P' := P2)
      (fun u h => ⟨h.1.1.1.lit,h.1.1.1.basisAt.columns,h.1.2.2,h.1.1.1.vecs i⟩) (fun _ => id)) (by decide)
    intro a b h fr out
    exact ⟨⟨⟨keepK h.1.1 fr (by decide) (by decide),h.1.2.1.keep fr (by decide) (by decide),(fr 147 (by decide)).trans h.1.2.2⟩,
      keepPair fr (by decide) (by decide) h.2⟩,out⟩
  have r4 : Fragment (op (.add widthArg wb 139)) Bk P3 P4 := by
    apply SlideCount.retain (widthArgU W (zwidth z) P3 (fun u h => h.1.1.1.1.wid) (fun u h => h.2)) (by decide)
    intro a b h fr out
    exact ⟨⟨⟨keepK h.1.1.1 fr (by decide) (by decide),h.1.1.2.1.keep fr (by decide) (by decide),
      (fr 147 (by decide)).trans h.1.1.2.2⟩,keepPair fr (by decide) (by decide) h.1.2⟩,out⟩
  have r5 : Fragment charge Bk P4 P5 := by
    apply SlideCount.retain (chargeU (W+zwidth z) x.localOps x.peak P4 (fun u h => h.2) (fun u h => h.1.1.2.1)
      (fun u h => h.1.1.1.1.lit)) (by decide)
    intro a b h fr _
    exact ⟨keepK h.1.1.1 fr (by decide) (by decide),(fr 147 (by decide)).trans h.1.1.2.2,keepPair fr (by decide) (by decide) h.1.2⟩
  have r6 : Fragment choose Bk P5 (Bounded vp d n) := by
    apply SlideCount.retain (chooseU x.out q z vp n i.val i.isLt hvp P5 (fun u h => h.1.2.1) (fun u h => h.1.2.2)
      (fun u h => h.2.1) (fun u h => h.2.2) (fun u h => h.1.1.vecs i) (fun u h => h.1.1.lit)) (by decide)
    intro _ _ _ _ h; exact h.1
  have path := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (SlideSwitch.skip Bk _))))))
  exact both path (fun u h => visit_path B z x h.1.1.basisAt h.1.1.lit h.1.1.wid h.2.2 h.1.1.fac hvp (h.1.1.vecs i)
    h.1.2.1 h.2.1)

theorem bodyU {m d} (B : Mat m d) (V : List (Coeff d)) (p s vp : ℕ) (hvp : 257<vp) (ops pk : ℕ) :
    Fragment Pick.body writes (fun u => PickIn B V p s vp u ∧ Ledger u ops pk)
      (fun u => Bounded vp d V.length u ∧ ((∃ sp : ℕ, u winner.val=(sp : ℤ) ∧ CoeffAt u sp (C5.pick B V).out) ∧
        Ledger u (ops+(C5.pick B V).localOps) (max pk (C5.pick B V).peak))) := by
  let n := V.length
  let res := scanned B V ops pk
  let I (j : ℕ) (u : Memory) := (PickIn B V p s vp u ∧ Chosen u (res j).out ∧ Bounded vp d n u) ∧
    Ledger u (res j).localOps (res j).peak
  have step (j : Fin n) : Fragment Pick.step visitWrites
      (fun u => I j.val u ∧ u 148=(j.val : ℤ) ∧ u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (I (j.val+1)) := by
    apply SlideCount.retain ((stepU B V p s vp hvp j (res j.val)).weaken (P' := fun u => I j.val u ∧ u 148=(j.val : ℤ) ∧
      u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (fun u h => ⟨h.1.1,h.1.2,h.2.1⟩) (fun _ => id)) (le_refl _)
    intro a b h fr out
    simp only [res,← Pick.scanned_next] at out
    exact ⟨⟨h.1.1.1.keep fr (by decide) (by decide),out.2.1,out.1⟩,out.2.2⟩
  have loop := UniformSupport.times 148 149 count Pick.step n I visitWrites (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun j a b fr h =>
      ⟨keepK h.1 fr (by decide) (by decide),h.2.keep fr (by decide) (by decide)⟩) step
  have init : Fragment (op (.const winner 0)) writes (fun u => PickIn B V p s vp u ∧ Ledger u ops pk)
      (fun u => I 0 u ∧ u count.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1) := by
    apply SlideCount.retain (SlideSwitch.literal {146} winner 0 (by decide) _) (by decide)
    intro a b h fr out
    have k := h.1.keep fr (by decide) (by decide)
    have z0 : b 146=0 := out
    exact ⟨⟨⟨k,z0,Or.inl z0⟩,h.2.keep fr (by decide) (by decide)⟩,k.ct,k.lit.1,k.lit.2.1⟩
  have path := init.seq ((SlideCount.retain loop (by decide) (fun _ _ _ _ h => h)).seq (SlideSwitch.skip writes (I n)))
  exact both (path.weaken (fun _ => id) (fun _ h => h.1.2.2)) (fun u h => Pick.body_path B V h.1.basisAt h.1.wid h.1.lit
    h.1.fac h.1.ct hvp h.1.vecs ops pk h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedPick
