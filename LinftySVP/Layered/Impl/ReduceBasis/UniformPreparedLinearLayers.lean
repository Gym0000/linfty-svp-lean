import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLinearChild
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerLoopV3

/-! Reachable layer tests and iterations with the revised enum width and the original step accounting. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

namespace Layers

def Site₂ {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n T : ℕ) (st : Model r) : Prop :=
  let q := test B st
  enumCallRuns₂ (initCols B) (Layer.targetValue B st.index) V p s (Layer.pointAt tb (r+1) n) vp (Layer.scratch tb m (r+1) n)
    (st.ops+q.localOps) (max st.peak q.peak) T

noncomputable def iterationWords₂ {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (k : ℕ) (st : Model r) :=
  let q := test B st
  max (thresholdBudget B st.index).width (max (doneWords B (Layer.lowerValue B st.index) st.table st.ops st.peak)
    (if q.out then 1 else layerNextWords₂ B V st.index k st.table (st.ops+q.localOps) (max st.peak q.peak)))

theorem iterationRun₂ {m r outer p vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (st : Model r) (k : ℕ)
    (old : UniformPreparedChild.EnumUniform) (pitch : 2*outer≤ T) (dimT : r+1≤ T) (extent : Enum.past (Layer.scratch tb m (r+1) n) m r≤ T)
    (aw : T.size≤ X) (budget : iterationWords₂ B V k st+addressBits T+2≤ X)
    (port : (test B st).out=false → Site₂ B V p (2*outer) vp tb n T st) (w : Window) (top : T≤ w.hi) (wide : X≤(w.env 0).width)
    (a : Memory) (h : Ready B V p (2*outer) vp tb n (k+1) st a) :
    ∃ u j, Steps w Layer.iteration a u j ∧ j≤ iterationSteps B V p (2*outer) vp tb n k st ∧
      (if (test B st).out then u Layer.remaining.val=0 ∧ u target.val=0 else Ready B V p (2*outer) vp tb n k (after B V k st) u) := by
  let q := test B st
  let lo := Layer.lowerValue B st.index
  let cp := Layer.scratch tb m (r+1) n
  have cpT : cp≤ T := (by dsimp [UniformVEnumIn.enumTop,Enum.past,Enum.valuesBase,Enum.firstSlot]; omega : cp≤ Enum.past cp m r).trans extent
  have area : tb+n*((r+1)+1)+(r+1)+2*m≤ T := cpT
  have hh := h.frame.base.data.tableHigh
  have bankCap : 257≤ T := by omega
  have cap := bankCap.trans top
  have costs : max (thresholdBudget B st.index).width (max (doneWords B lo st.table st.ops st.peak)
      (if q.out then 1 else layerNextWords₂ B V st.index k st.table (st.ops+q.localOps) (max st.peak q.peak)))+T.size+2≤ X := budget
  obtain ⟨thW,dnW⟩ : (thresholdBudget B st.index).width≤ X ∧ doneWords B lo st.table st.ops st.peak≤ X := by omega
  obtain ⟨b,i,th,tf,ab,low⟩ := thresholdIn B V st.index w ⟨cap,thW.trans wide⟩ a ⟨h.frame,h.index⟩
  have hb := h.frame.keep (H:=∅) (ab.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
  have geo : ScoreRoom m (r+1) p (2*outer) 0 T := ⟨bankCap,by omega,dimT,pitch,fun a b => by have := h.frame.base.data.before a b; omega,Or.inl rfl⟩
  obtain ⟨c,l,done,df,bc,flagR,paid⟩ := doneIn B lo st.table st.ops st.peak geo (by rw [h.size]; omega) aw dnW w ⟨top,wide⟩ b
    ⟨⟨hb.base.mat,hb.wb,hb.base.literals,h.table.keep ab (by decide),hb.table,low⟩,h.size ▸ hb.slots,h.cash.keep ab (by decide) (by decide)⟩
  have ac : SameOutside (Layer.lowerRegs∪Layer.doneRegs) a c := (ab.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
  have hc := h.frame.keep (H:=∅) (ac.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
  have tab := h.table.keep ac (by decide)
  have pre := appendSteps (xs:=Layer.lowerParts) (ys:=[Layer.doneBody]) th (done.seq (Steps.skip _ _))
  let branch := Named.Stmt.ifPos Layer.finished (op (.const Layer.remaining 0)) Layer.next
  have pack {u j} (path : Steps w branch c u j) := appendSteps (xs:=Layer.lowerParts++[Layer.doneBody]) (ys:=[branch]) pre (path.seq (Steps.skip _ _))
  have ob : 1≤ X := by omega
  have oneW : bits (1:ℤ)≤(w.env 0).width := ob.trans wide
  have zW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  change c Layer.finished.val=Layer.boolWord q.out at flagR
  change l≤ doneSteps B lo st.table st.ops st.peak at df
  cases eq : q.out with
  | true =>
    have tag : c Layer.finished.val=1 := by simpa [eq,Layer.boolWord] using flagR
    let set : I := .const Layer.remaining 0
    have ok : safeOp w c (set.lower bank 0) := by simp [set,Layer.remaining,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zW]; omega
    have yes := Steps.ifTrue (r:=Layer.finished) (b:=Layer.next) (by rw [tag]; decide) cap (tag ▸ oneW) (Steps.atom set (by simp [set,Named.Op.lower]) ok)
    refine ⟨_,_,pack yes,?_,?_⟩
    · change i+(l+0)+((1+1)+0)≤(thresholdBudget B st.index).steps+(doneSteps B lo st.table st.ops st.peak+(if q.out then 2 else _))
      rw [eq]; simp only [ite_true]; omega
    · simp only [ite_true]
      have tC : c 165=0 := (ac 165 (by decide)).trans h.target
      constructor
      · simp [set,Layer.remaining,Named.Op.lower,bank,Op.eval]
      · simpa [set,Layer.remaining,target,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using tC
  | false =>
    have tag : c Layer.finished.val=0 := by simpa [eq,Layer.boolWord] using flagR
    have nw : layerNextWords₂ B V st.index k st.table (st.ops+q.localOps) (max st.peak q.peak)+addressBits T+2≤ X := by
      rw [eq] at costs; change _+T.size+2≤_; simp only [Bool.false_eq_true,ite_false] at costs; omega
    have cix := (ac _ (by decide)).trans h.index
    have rem := (ac _ (by decide)).trans h.fuel
    obtain ⟨e,k',next,nf,tr⟩ := layerNextOfEnumRuns₂ B V st.index k st.table (st.ops+q.localOps) (max st.peak q.peak)
      old pitch dimT extent aw nw (port eq) w top wide c hc tab h.size cix rem paid
    obtain ⟨e',ref,_,he,te,se,ie,ke,billed⟩ := Layer.next_path hc st.index k cix rem st.table tab h.size _ _ paid
    obtain rfl : e=e' := ref.memory next
    have no := Steps.ifFalse (r:=Layer.finished) (a:=op (.const Layer.remaining 0)) (by rw [tag]; decide) cap (tag ▸ zW) next
    refine ⟨_,_,pack no,?_,?_⟩
    · change i+(l+0)+((1+k'+2)+0)≤(thresholdBudget B st.index).steps+(doneSteps B lo st.table st.ops st.peak+(if q.out then 2 else _))
      rw [eq]; simp only [Bool.false_eq_true,ite_false]; dsimp only [q] at nf; omega
    · simp only [Bool.false_eq_true,ite_false]
      have nextState : Ready B V p (2*outer) vp tb n k (after B V k st) e := ⟨he,te,se,ie,ke,tr,billed⟩
      exact nextState.control

noncomputable def repeatWords₂ {m r} (B : Mat m (r+1)) (V : List (Coeff r)) : ℕ → Model r → ℕ
  | 0,_ => 1
  | k+1,st => max (max 1 (k+1).size) (max (iterationWords₂ B V k st)
      (if (test B st).out then 1 else repeatWords₂ B V k (after B V k st)))

/-- Only the enum occurrences on nonterminal iterations of the deterministic
model trace need a window witness. The physical test is checked against this
same model before each occurrence. -/
def EnumSites₂ {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n T : ℕ) : ℕ → Model r → Prop
  | 0,_ => True
  | k+1,st => (test B st).out=false →
      Site₂ B V p s vp tb n T st ∧ EnumSites₂ B V p s vp tb n T k (after B V k st)

theorem repeatOfEnum₂ {m r outer p vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (old : UniformPreparedChild.EnumUniform)
    (pitch : 2*outer≤ T) (dim : r+1≤ T) (extent : Enum.past (Layer.scratch tb m (r+1) n) m r≤ T)
    (w : Window) (top : T≤ w.hi) (wide : X≤(w.env 0).width) (k : ℕ) (st : Model r)
    (budget : repeatWords₂ B V k st+addressBits T+2≤ X) (calls : EnumSites₂ B V p (2*outer) vp tb n T k st)
    (a : Memory) (start : Ready B V p (2*outer) vp tb n k st a) :
    ∃ u j, Steps w Layer.repeatText a u j ∧ j≤ repeatSteps B V p (2*outer) vp tb n k st ∧ u target.val=0 := by
  have cpT : Layer.scratch tb m (r+1) n≤ T := (by dsimp [Enum.past,Enum.valuesBase,Enum.firstSlot]; omega :
    Layer.scratch tb m (r+1) n≤ Enum.past (Layer.scratch tb m (r+1) n) m r).trans extent
  have hi := start.frame.base.data.tableHigh
  have cap : 257≤ w.hi := by dsimp [Layer.scratch] at cpT; omega
  have aw : T.size≤ X := by change _+T.size+2≤ X at budget; omega
  have zW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  induction k generalizing st a with
  | zero =>
    have zero : a Layer.remaining.val=0 := start.fuel
    exact ⟨_,_,Steps.whileDone (by rw [zero]; decide) cap (zero ▸ zW),le_rfl,
      by simpa [Finsupp.update_apply,show ctl=256 from rfl,target] using start.target⟩
  | succ k ih =>
    let next := after B V k st
    let q := test B st
    have allW : max (max 1 (k+1).size) (max (iterationWords₂ B V k st) (if q.out then 1 else repeatWords₂ B V k next))+T.size+2≤ X := budget
    have iterW : iterationWords₂ B V k st+addressBits T+2≤ X := by change _+T.size+2≤_; omega
    have guard : bits (a Layer.remaining.val)≤(w.env 0).width := by
      rw [start.fuel]; exact (by change (k+1).size≤ X; omega : bits (((k+1:ℕ):ℤ))≤ X).trans wide
    obtain ⟨b,i,step,jf,result⟩ := iterationRun₂ B V st k old pitch dim extent aw iterW (fun eq => (calls eq).1) w top wide a start
    let restFee := if q.out then 3 else repeatSteps B V p (2*outer) vp tb n k next
    change (if q.out then _ else _) at result
    have continuation : ∃ u j, Steps w Layer.repeatText (b.update ctl 1) u j ∧ j≤restFee ∧ u target.val=0 := by
      cases stop : q.out with
      | true =>
        simp only [restFee,stop,ite_true] at result ⊢
        have off := (SameOutside.update_singleton b ctl 1 _ (by decide)).trans result.1
        exact ⟨_,3,Steps.whileDone (by rw [off]; decide) cap (off ▸ zW),le_rfl,
          by simpa [Finsupp.update_apply,target,show ctl=256 from rfl] using result.2⟩
      | false =>
        simp only [restFee,stop,Bool.false_eq_true,ite_false] at result allW ⊢
        exact ih next (by change _+T.size+2≤_; omega) (calls stop).2 _ result.control
    obtain ⟨u,j,tail,fee,targetU⟩ := continuation
    refine ⟨u,_,Steps.whileMore (by (rw [start.fuel]; positivity)) cap guard step tail,?_,targetU⟩
    change 1+i+2+j≤3+iterationSteps B V p (2*outer) vp tb n k st+restFee
    omega

theorem loopOfEnum₂ {m r outer p vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (ops pk : ℕ) (old : UniformPreparedChild.EnumUniform)
    (pitch : 2*outer≤ T) (dim : r+1≤ T) (extent : Enum.past (Layer.scratch tb m (r+1) n) m r≤ T)
    (w : Window) (top : T≤ w.hi) (wide : X≤(w.env 0).width)
    (budget : repeatWords₂ B V (layerFuel B) (initial B n ops pk)+addressBits T+2≤ X)
    (calls : EnumSites₂ B V p (2*outer) vp tb n T (layerFuel B) (initial B n ops pk))
    (a : Memory) (start : Ready B V p (2*outer) vp tb n (layerFuel B) (initial B n ops pk) a) :
    ∃ u j, Steps w Layer.loop a u j ∧ j≤1+repeatSteps B V p (2*outer) vp tb n (layerFuel B) (initial B n ops pk) ∧ u target.val=0 := by
  let st := initial B n ops pk
  have fuelEq : layerFuel B=Nat.sqrt ⌈(∑ j,gsSq B j)/gsSq B (Fin.last r)⌉₊+3 := rfl
  let k := layerFuel B-1
  have eq : layerFuel B=k+1 := by dsimp [k]; omega
  have pos : 0<a Layer.remaining.val := by rw [start.fuel]; exact_mod_cast (by omega : 0<layerFuel B)
  have bitsFuel : (layerFuel B).size≤ repeatWords₂ B V (layerFuel B) st := by
    rw [eq]; exact (le_max_right ..).trans (le_max_left ..)
  change repeatWords₂ B V (layerFuel B) st+addressBits T+2≤X at budget
  have cpT : Layer.scratch tb m (r+1) n≤ T := (by dsimp [Enum.past,Enum.valuesBase,Enum.firstSlot]; omega :
    Layer.scratch tb m (r+1) n≤ Enum.past (Layer.scratch tb m (r+1) n) m r).trans extent
  have ht := start.frame.base.data.tableHigh
  have cap : 257≤ w.hi := by dsimp [Layer.scratch] at cpT; omega
  obtain ⟨u,i,go,fee,z⟩ := repeatOfEnum₂ B V old pitch dim extent w top wide (layerFuel B) st budget calls a start
  exact ⟨_,_,Steps.ifTrue pos cap (start.fuel ▸ (bitsFuel.trans (by omega)).trans wide) go,Nat.add_le_add_left fee 1,z⟩

end Layers

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
