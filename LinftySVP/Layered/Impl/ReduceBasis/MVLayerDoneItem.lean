import LinftySVP.Layered.Impl.ReduceBasis.MVOriginScore
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTable
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel
theorem BasisAt.keepBank {m d B p s a b D} (h : @BasisAt m d B p s a) (fr : SameOutside D a b)
    (bank : D⊆Face.bankArea) (regs : ∀ i∈({160,161,162,164} : Finset ℕ),i∉D) : BasisAt B p s b := by
  have hp := h.above
  have high (i : ℕ) (hi : 257 < i) : i∉D := fun x => by have := bank x; simp [Face.bankArea] at this; omega
  exact ⟨(fr _ (regs _ (by decide))).trans h.height,(fr _ (regs _ (by decide))).trans h.columns,
    (fr _ (regs _ (by decide))).trans h.first,(fr _ (regs _ (by decide))).trans h.pitch,hp,fun i j =>
      keepPair fr (high _ (by omega)) (high _ (by omega)) (h.cell i j)⟩
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def boolWord (b : Bool) : ℤ := if b then 1 else 0
def doneRegs : Finset ℕ := locals 152 ∪ {154,216,217,220}
def doneStepRegs := (doneRegs.erase 148).erase 149
def doneAction {m d} (B : Mat m d) (lo : ℚ) (yes : Bool) : Option (Coeff d × Bool) → Run Bool
  | none => paid 1 false
  | some (z,_) => C5.arithmetic (width B+zwidth z) (yes && decide (C5.score B 0 z≤lo))

private theorem compareDone (a : Memory) (x lo : ℚ) (old : Bool) (val : Rational.Pair a 108 x)
    (bound : Rational.Pair a 218 lo) (done : a finished.val=boolWord old) :
    ∃ b, Physical (qle metric lower .skip (op (.const finished 0))) a b ∧ SameOutside {47,48,49,220,ctl} a b ∧
      b finished.val=boolWord (old && decide (x≤lo)) := by
  let os : Ops := [.mul addr lower (metric+1),.mul aux metric (lower+1),.sub flag aux addr]
  let b := evalBlock os a
  obtain ⟨lt,st,fr⟩ := qlt_path (a := lower) (b := metric) bound val (by decide) (by decide) (by decide) (by decide)
  by_cases good : x≤lo
  · have off : ¬0 < b flag.val := fun on => not_lt_of_ge good (lt.mp on)
    have reset := (fr.mono (show ({47,48,49} : Finset ℕ)⊆({47,48,49,ctl} : Finset ℕ) by decide)).update (by decide : ctl∈({47,48,49,ctl} : Finset ℕ)) 1
    exact ⟨_,st.seq (Physical.no (r := flag) (a := op (.const finished 0)) off (Physical.skip b)),reset.mono (by decide),
      by simpa [good] using (reset _ (by decide)).trans done⟩
  · have pos := lt.mpr (lt_of_not_ge good)
    have clear : Physical (op (.const finished 0)) b (b.update 220 0) := Physical.instruction _ _ (by simp [Named.Op.lower])
    exact ⟨_,st.seq (Physical.yes (r := flag) (b := (.skip : Text)) pos clear),
      (fr.mono (by decide : ({47,48,49} : Finset ℕ)⊆({47,48,49,220,ctl} : Finset ℕ))).update (by decide : 220∈({47,48,49,220,ctl} : Finset ℕ)) 0,
      by simp [good,boolWord,finished]⟩

theorem done_item_path {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (tb p s : ℕ) (a : Memory) (i : Fin A.size)
    (mat : BasisAt B p s a) (wB : a wb.val=(width B : ℤ)) (lit : Literals a) (tab : Slots.At A tb a)
    (ptr : a table.val=(tb : ℤ)) (ix : a 148=(i.val : ℤ)) (bound : Rational.Pair a 218 lo)
    (yes : Bool) (ops pk : ℕ) (done : a finished.val=boolWord yes) (cash : Ledger a ops pk) :
    let r := doneAction B lo yes A[i]
    ∃ b, Physical doneItem a b ∧ SameOutside doneStepRegs a b ∧ b finished.val=boolWord r.out ∧
      Ledger b (ops+r.localOps) (max pk r.peak) := by
  intro r
  let k := Slots.atIndex tb d i.val
  have hi : 257<k := by have := tab.above; dsimp [k,Slots.atIndex]; omega
  obtain ⟨b,loc,ab,whereAt⟩ := Slots.entry_path tb d i.val a 150 148 (by decide) ptr mat.columns ix lit.2.1
  let read : I := .load flag 150
  let c := (read.lower bank 0).eval b false
  have load := Physical.instruction read b (by simp [read,Named.Op.lower])
  have bc : SameOutside {47} b c := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  let base : Finset ℕ := {47,48,150}
  have ac : SameOutside base a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have bk := (ab k (by simp; omega)).trans (Pop.slot_tag (tab.entries i))
  have bp : b 150=(k : ℤ) := whereAt
  have tag : c flag.val=Pop.tag A[i] := by simp [c,read,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bp,bk]
  cases entry : A[i] with
  | none =>
    let os : Ops := [inc ledger,.const finished 0]
    obtain ⟨no, fr⟩ := Physical.blockFrame os c {216,220}
    have last := (fr.mono (show ({216,220} : Finset ℕ)⊆doneStepRegs by decide)).update (by decide : ctl∈doneStepRegs) 1
    have amount : c 216=(ops : ℤ) := (ac _ (by decide)).trans cash.1
    have peakC : c 217=(pk : ℤ) := (ac _ (by decide)).trans cash.2
    have oneC := (ac 45 (by decide)).trans lit.2.1
    have off : ¬0 < c flag.val := by norm_num [tag,entry,Pop.tag]
    refine ⟨_,loc.seq (load.seq ((Physical.no (r := flag) off no).seq (Physical.skip _))),
      (ac.mono (by decide)).trans last,?_,?_,?_⟩ <;>
      simp [r,entry,doneAction,C5.paid,os,boolWord,ledger,peak,finished,inc,one,evalBlock,Named.Op.lower,
        bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,amount,peakC,oneC]
  | some data =>
    obtain ⟨z,b⟩ := data
    let move : I := .add 151 150 one
    let e := (move.lower bank 0).eval c false
    have first := Physical.instruction move c (by simp [move,Named.Op.lower])
    have ce : SameOutside {151} c e := (SameOutside.refl _ _).update (by decide : 151∈({151} : Finset ℕ)) _
    let K : Finset ℕ := {47,48,150,151}
    have ae : SameOutside K a e := (ac.mono (by decide)).trans (ce.mono (by decide))
    have pc := (bc _ (by decide)).trans bp
    have oneC := (ac 45 (by decide)).trans lit.2.1
    have zp : e 151=((k+1 : ℕ) : ℤ) := by simp [e,move,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pc,oneC]
    have old := (tab.keep ae (by decide)).entries i
    rw [entry] at old
    have vec : CoeffAt e (k+1) z := Or.inr ⟨by omega,old.2⟩
    have le := local_literals (ae.mono (by decide : K⊆locals 152)) lit
    obtain ⟨g,w,eg,zWidth⟩ := coeffWidth_path 151 139 (k+1) z e (by decide) (by decide) (by decide)
      (by decide) le ((ae _ (by decide)).trans mat.columns) zp vec
    let argOp : I := .add widthArg wb 139
    let f := (argOp.lower bank 0).eval g false
    have argExec := Physical.instruction argOp g (by simp [argOp,Named.Op.lower])
    have gf : SameOutside {154} g f := (SameOutside.refl _ _).update (by decide : 154∈({154} : Finset ℕ)) _
    let J := (K ∪ insert 139 (locals 67)) ∪ {154}
    have af : SameOutside J a f := ((ae.mono (by decide)).trans (eg.mono (by decide))).trans (gf.mono (by decide))
    have bw : g 152=(width B : ℤ) := (eg _ (by decide)).trans ((ae _ (by decide)).trans wB)
    change g 139=(zwidth z : ℤ) at zWidth
    have arg : f widthArg.val=((width B+zwidth z : ℕ) : ℤ) := by
      simp [f,argOp,widthArg,wb,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bw,zWidth]
    obtain ⟨u,bill,fu,paid⟩ := charge_path f _ ops pk arg (cash.keep af (by decide) (by decide))
      (local_literals (af.mono (by decide : J⊆locals 155)) lit)
    have before : SameOutside (J ∪ billWrites) a u := (af.mono Finset.subset_union_left).trans (fu.mono Finset.subset_union_right)
    have basisU : BasisAt B p s u := (mat.keep (by decide : 155≤160) (af.mono (by decide))).keepBank fu (by decide) (by decide)
    have vecU := ((vec.bank eg (by decide)).bank gf (by decide)).bank fu (by decide)
    obtain ⟨v,score,uv,val⟩ := origin_score_path B z 151 basisU vecU ((fu _ (by decide)).trans ((gf _ (by decide)).trans ((eg _ (by decide)).trans zp)))
      (local_literals (before.mono (by decide : J ∪ billWrites⊆locals 256)) lit) (by decide)
    have av : SameOutside ((J∪billWrites)∪locals 110) a v := (before.mono Finset.subset_union_left).trans (uv.mono Finset.subset_union_right)
    obtain ⟨y,cmp,vy,answer⟩ := compareDone v _ lo yes val (keepPair av (by decide) (by decide) bound) ((av _ (by decide)).trans done)
    have on : 0 < c flag.val := by cases b <;> norm_num [tag,entry,Pop.tag]
    have path := first.seq (w.seq (argExec.seq (bill.seq (score.seq (cmp.seq (Physical.skip _))))))
    refine ⟨y,loc.seq (load.seq ((Physical.yes (r := flag) on path).seq (Physical.skip _))),
      (av.mono (by decide)).trans (vy.mono (by decide)),?_,?_⟩
    · simpa [r,entry,doneAction,C5.arithmetic] using answer
    · simpa [r,entry,doneAction,C5.arithmetic] using (paid.keep uv (by decide) (by decide)).keep vy (by decide) (by decide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
