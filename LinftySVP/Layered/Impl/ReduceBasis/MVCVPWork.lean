import LinftySVP.Layered.Impl.ReduceBasis.MVCVPInit
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPSweep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
open Algorithm Structured Kit C5 ArrayKernel MVTrace
set_option maxRecDepth 12000

def height {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) := (⌈(C5.face B t V).out.1⌉₊).size
def tailResult {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :=
  let k := height B V t
  Dyadic.descend B V t (k+1) (2^k) 0

theorem model_eq {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    C5.cvp B V t=
      let head := C5.face B t V
      let tail := tailResult B V t
      ⟨tail.out,head.localOps+tail.localOps,tail.calls,max head.peak tail.peak⟩ := by
  rw [← Dyadic.fromTarget_eq]
  simp only [Dyadic.fromTarget,Bind.bind,Face.no_calls,List.nil_append,tailResult,height]

theorem calls_nil {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) : (C5.cvp B V t).calls=[] := by
  have loop (n s : ℕ) (z : Coeff d) : (Dyadic.descend B V t n s z).calls=[] := by
    induction n generalizing s z with
    | zero => rfl
    | succ n ih => simp [Dyadic.descend,Bind.bind,Walk.calls_nil,ih]
  rw [model_eq]; exact loop _ _ _

def regs : Finset ℕ := Face.writes ∪ vecTemps ∪ scaleWrites ∪ sweepRegs
def writes (m d zp xp : ℕ) := regs ∪ (words zp d ∪ words xp (2*m))

theorem body_path {m d B t V p s tp vp zp xp a} (input : @Face.Input m d B t V p s tp vp a)
    (lay : Walk.Arrangement B V p s tp vp zp xp) (cp : a current.val=(zp : ℤ)) (rp : a residual.val=(xp : ℤ))
    (ops pk : ℕ) (cash : Ledger a ops pk) :
    let r := C5.cvp B V t
    ∃ u, Physical body a u ∧ SameOutside (writes m d zp xp) a u ∧ CoeffAt u zp r.out ∧
      Ledger u (ops+r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp u := by
  intro r
  let k := height B V t
  let D := writes m d zp xp
  obtain ⟨b,first,ab,sel,price⟩ := Face.body_path B t V input ops pk cash
  have hb := input.keep ab
  obtain ⟨c,clear,bc,zero⟩ := fillZero_path current zp b lay.above (by decide) ((ab _ (by decide)).trans cp)
    hb.matrix.columns hb.literals
  have hc := clear_input hb lay bc
  have saved (i : R) (hi : 120 ≤ i.val) := outside_cursor lay.above bc i hi
  have pair : Rational.Pair c 132 (C5.face B t V).out.1 :=
    ⟨(saved 132 (by decide)).trans sel.ratioVal.num,(saved 133 (by decide)).trans sel.ratioVal.den⟩
  obtain ⟨e,init,ce,lv,sc,fu⟩ := scale_path c _ (Face.nonneg B t V) d pair hc.matrix.columns hc.literals
  have he := keep_input hc ce (by decide) (by decide)
  have curr := (ce current.val (by decide)).trans ((saved current (by decide)).trans ((ab _ (by decide)).trans cp))
  have outp := (ce residual.val (by decide)).trans ((saved residual (by decide)).trans ((ab _ (by decide)).trans rp))
  have cashC := Ledger.mk ((saved ledger (by decide)).trans price.1) ((saved peak (by decide)).trans price.2)
  obtain ⟨u,loop,eu,zU,bill,last⟩ := sweep_path he lay 0 (zero.bank ce (by decide)) (k+1) (2^k) _ _
    lv sc fu curr outp (cashC.keep ce (by decide) (by decide))
  have run := Physical.append (xs := scaleParts) (ys := [sweep]) init (loop.seq (Physical.skip _))
  have push {W : Finset ℕ} (sub : W⊆regs) : W⊆D := sub.trans Finset.subset_union_left
  have mid : vecTemps ∪ words zp d⊆D := Finset.union_subset_union (by decide) Finset.subset_union_left
  have tail : sweepWrites m d zp xp⊆D := Finset.union_subset_union (by decide : sweepRegs⊆regs) (by rfl)
  have frame := (((ab.mono (push (by decide))).trans (bc.mono mid)).trans (ce.mono (push (by decide)))).trans (eu.mono tail)
  refine ⟨u,first.seq (clear.seq run),frame,?_,?_,last⟩
  · simpa only [r,model_eq,tailResult,k] using zU
  · simpa only [r,model_eq,tailResult,k,Nat.add_assoc,max_assoc] using bill

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
