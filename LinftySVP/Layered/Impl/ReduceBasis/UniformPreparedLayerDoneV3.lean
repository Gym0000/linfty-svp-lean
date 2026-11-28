import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedDoneItemV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
open UniformPreparedLayerDone (DoneIn)
open MV.Layer (donePrefix done_succ doneStepRegs doneRegs doneItem doneBody boolWord)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private noncomputable def slotWords {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (ops pk : ℕ) (i : Fin A.size) :=
  let v := donePrefix B lo A ops pk i.val
  Done.itemWords B lo A[i] v.localOps v.peak
private noncomputable def slotSteps {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (ops pk : ℕ) (i : Fin A.size) :=
  let v := donePrefix B lo A ops pk i.val
  Done.itemSteps B lo A[i] v.localOps v.peak
noncomputable def doneWords {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (ops pk : ℕ) :=
  max (max 1 A.size.size) (Finset.univ.sup (slotWords B lo A ops pk))
noncomputable def doneSteps {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (ops pk : ℕ) :=
  1+SlideMeasure.cost A.size (Finset.univ.sup (slotSteps B lo A ops pk))

theorem doneIn {m r tb p s T X : ℕ} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) (ops pk : ℕ)
    (geo : ScoreRoom m (r+1) p s 0 T) (tableRoom : tb+A.size*((r+1)+1)≤T) (aw : T.size≤X) (words : doneWords B lo A ops pk≤X) :
    FragmentIn doneBody doneRegs (fun v => DoneIn B lo A tb p s v ∧ v 187=(A.size:ℤ) ∧ Ledger v ops pk)
      (fun b => b 220=boolWord (C5.layerDone B A lo).out ∧ Ledger b (ops+(C5.layerDone B A lo).localOps) (max pk (C5.layerDone B A lo).peak))
      ⟨doneSteps B lo A ops pk,T,X⟩ := by
  apply runWithSpec (fun _ h => Layer.done_path B lo A h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1
    h.1.2.2.2.2.1 h.2.1 h.1.2.2.2.2.2 ops pk h.2.2)
  rintro w fit v ⟨data,len,cash⟩
  let S := donePrefix B lo A ops pk
  let I (k : ℕ) (a : Memory) := DoneIn B lo A tb p s a ∧ a 220=boolWord (S k).out ∧ Ledger a (S k).localOps (S k).peak
  let fee := Finset.univ.sup (slotSteps B lo A ops pk)
  have step (k : Fin A.size) : FragmentIn doneItem doneStepRegs
      (fun a => I k.val a ∧ a 148=(k.val:ℤ) ∧ a 149=((A.size-k.val:ℕ):ℤ) ∧ a 45=1) (I (k.val+1)) ⟨fee,T,X⟩ := by
    have fw := Finset.le_sup (s:=Finset.univ) (f:=slotSteps B lo A ops pk) (Finset.mem_univ k)
    have kw := (Finset.le_sup (s:=Finset.univ) (f:=slotWords B lo A ops pk) (Finset.mem_univ k)).trans ((le_max_right ..).trans words)
    have kit := Done.itemIn B lo A k (S k.val).out (S k.val).localOps (S k.val).peak geo tableRoom aw kw
    have bounded := kit.widen (B:=⟨fee,T,X⟩) fw le_rfl le_rfl
    refine bounded.retainInput (fun _ h => ⟨h.1.1,h.2.1,h.1.2.1,h.1.2.2⟩) ?_
    intro a b h fr out
    exact ⟨h.1.1.keep fr (by decide) (by decide),by simpa only [S,done_succ,Bind.bind] using out⟩
  have loop := FragmentIn.times 148 149 slots doneItem A.size fee T X I doneStepRegs (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ fr h => ⟨h.1.keep fr (by decide) (by decide),(fr 220 (by decide)).trans h.2.1,
      h.2.2.keep fr (by decide) (by decide)⟩) geo.bank ((le_max_left ..).trans words) step
  let a := v.update 220 1
  have va : SameOutside {220} v a := (SameOutside.refl _ _).update (by decide : 220∈({220}:Finset ℕ)) 1
  have setup : Steps w (op (.const Layer.finished 1)) v a 1 :=
    constStep Layer.finished 1 (geo.bank.trans fit.1)
    ((le_max_left ..).trans ((le_max_left ..).trans (words.trans fit.2)))
  have ha := data.keep va (by decide) (by decide)
  have start : I 0 a := ⟨ha,by simp [a,S,donePrefix,boolWord],cash.keep va (by decide) (by decide)⟩
  obtain ⟨u,k,run,kf,_⟩ := loop w fit a ⟨start,(va 187 (by decide)).trans len,ha.2.2.1.1,ha.2.2.1.2.1⟩
  refine ⟨_,_,setup.seq (run.seq (Steps.skip _ _)),?_⟩
  change 1+(k+0)≤1+SlideMeasure.cost A.size fee
  simpa only [Nat.add_zero] using Nat.add_le_add_left kf 1

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
