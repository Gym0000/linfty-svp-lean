import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedDoneOccupied
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSlotBounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Done
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedLayerDone (DoneIn)
set_option linter.unusedSimpArgs false

noncomputable def itemWords {m d} (B : Mat m d) (lo : ℚ) (e : Option (Coeff d × Bool)) (ops pk : ℕ) :=
  max 2 (match e with | none => ops.size | some (z,_) => hitWords B z lo ops pk)
noncomputable def itemSteps {m d} (B : Mat m d) (lo : ℚ) (e : Option (Coeff d × Bool)) (ops pk : ℕ) :=
  match e with | none => 9 | some (z,_) => 5+hitSteps B z lo ops pk

theorem itemIn {m d tb p s T X : ℕ} (B : Mat m d) (lo : ℚ) (A : Table d) (i : Fin A.size) (yes : Bool) (ops pk : ℕ)
    (geo : ScoreRoom m d p s 0 T) (endAt : tb+A.size*(d+1)≤ T) (aw : T.size≤ X) (words : itemWords B lo A[i] ops pk≤ X) :
    FragmentIn Layer.doneItem Layer.doneStepRegs
      (fun a => DoneIn B lo A tb p s a ∧ a 148=(i.val:ℤ) ∧ a 220=Layer.boolWord yes ∧ Ledger a ops pk)
      (fun b => b 220=Layer.boolWord (Layer.doneAction B lo yes A[i]).out ∧
        Ledger b (ops+(Layer.doneAction B lo yes A[i]).localOps) (max pk (Layer.doneAction B lo yes A[i]).peak))
      ⟨itemSteps B lo A[i] ops pk,T,X⟩ := by
  apply runWithSpec (fun a h => Layer.done_item_path B lo A tb p s a i
    h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 h.2.1 h.1.2.2.2.2.2 yes ops pk h.2.2.1 h.2.2.2)
  rintro w fit v ⟨h,idx,_,cash⟩
  let k := Slots.atIndex tb d i.val
  have off := Nat.mul_le_mul_right (d+1) i.isLt
  rw [Nat.succ_mul] at off
  have th := h.2.2.2.1.above
  have hi : 257<k := by dsimp [k,Slots.atIndex]; omega
  have endRow : k+1+d≤ T := by dsimp [k,Slots.atIndex]; omega
  have ij : i.val≤ i.val*(d+1) := Nat.le_mul_of_pos_right i.val (by omega)
  have cap := geo.bank.trans fit.1
  have twoW : 2≤ X := (le_max_left ..).trans words
  have oneW : bits (1:ℤ)≤(w.env 0).width := (by omega : 1≤ X).trans fit.2
  have zW : bits (0:ℤ)≤(w.env 0).width := Nat.zero_le _
  obtain ⟨a,j,address,jf,va,ptr⟩ := slotEntryIn 150 148 tb d i.val T X (by decide) geo.bank aw (by change k≤ T; omega)
    (by omega) (by omega) w fit v ⟨h.2.2.2.2.1,h.1.columns,idx,h.2.2.1.2.1⟩
  have ha := h.keep va (by decide) (by decide)
  have tagW : bits (Pop.tag A[i])≤ X := by
    cases e : A[i] with
    | none => exact Nat.zero_le _
    | some x =>
      obtain ⟨z,b⟩ := x
      cases b
      · simpa only [Pop.tag,Bool.false_eq_true,if_false] using (show bits (1:ℤ)≤ X from (by omega : 1≤ X))
      · simpa only [Pop.tag,if_true] using (show bits (2:ℤ)≤ X from twoW)
  obtain ⟨b,l,load,lf,ab,val⟩ := loadAtIn flag 150 k T X (Pop.tag A[i]) geo.bank (by omega)
    ((Nat.size_le_size (by omega : k≤ T)).trans aw) tagW w fit a ⟨ptr,Pop.slot_tag (ha.2.2.2.1.entries i)⟩
  have vb : SameOutside ({48,150,47}:Finset ℕ) v b := (va.mono (by decide)).trans (ab.mono (by decide))
  have hb := h.keep vb (by decide) (by decide)
  have charged := cash.keep vb (by decide) (by decide)
  have flagW : bits (b flag.val)≤(w.env 0).width := val ▸ tagW.trans fit.2
  cases e : A[i] with
  | none =>
    have stop : ¬0<b flag.val := by rw [val,e]; simp [Pop.tag]
    let os : Ops := [inc ledger,.const Layer.finished 0]
    have old : b 216=(ops:ℤ) := charged.1
    have ow : ops.size≤ X := by simpa only [e,itemWords,max_le_iff] using (le_max_right 2 ops.size |>.trans (by simpa only [e,itemWords] using words))
    have safe : safeBlock w os b := by
      simp [os,inc,ledger,one,Layer.finished,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        Op.eval,Finsupp.update_apply,old,hb.2.2.1.2.1,show addressBits ops≤_ from ow.trans fit.2,oneW,zW] <;> omega
    refine ⟨_,_,address.seq (load.seq ((Steps.ifFalse stop cap flagW (Steps.block os safe)).seq (Steps.skip _ _))),?_⟩
    change j≤3 at jf; change l≤1 at lf
    change j+(l+((1+2+2)+0))≤9; omega
  | some pair =>
    obtain ⟨z,bb⟩ := pair
    have on : 0<b flag.val := by rw [val,e]; cases bb <;> norm_num [Pop.tag]
    have rep : CoeffAt b (k+1) z := by
      have st := hb.2.2.2.1.entries i
      rw [e] at st
      exact Or.inr ⟨by omega,fun a => by simpa only [k,Nat.add_assoc] using st.2 a⟩
    have rowGeo : ScoreRoom m d p s (k+1) T := ⟨geo.bank,geo.rows,geo.columns,geo.stride,geo.cells,Or.inr endRow⟩
    have hh : hitWords B z lo ops pk≤ X := (le_max_right 2 _).trans (by simpa only [e,itemWords] using words)
    obtain ⟨u,g,hit,gf⟩ := occupiedRun B z lo A ops pk rowGeo endRow aw hh w fit b hb ((ab 150 (by decide)).trans ptr) rep charged
    refine ⟨_,_,address.seq (load.seq ((Steps.ifTrue on cap flagW hit).seq (Steps.skip _ _))),?_⟩
    change j≤3 at jf; change l≤1 at lf
    change j+(l+((1+g)+0))≤5+hitSteps B z lo ops pk; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Done
