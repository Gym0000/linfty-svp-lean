import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertList
import LinftySVP.Layered.Impl.ReduceBasis.MVCounterFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def nextRegs := childRegs ∪ foldRegs ∪ {209,210,216,ctl}
def nextHeap (tb m r n : ℕ) := Finset.Ico tb (Enum.past (scratch tb m (r+1) n) m r)
def nextWrites (tb m r n : ℕ) := nextRegs∪nextHeap tb m r n
def neighborResult {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i : ℕ) := C5.enumerate (C5.initCols B) V (targetValue B i)
def inserted {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (i : ℕ) (A : Table (r+1)) :=
  (neighborResult B V i).out.foldlM (C5.layerInsert B i) A

set_option maxHeartbeats 850000 in
theorem next_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (i k : ℕ)
    (idx : a index.val=(i : ℤ)) (left : a remaining.val=((k+1 : ℕ) : ℤ)) (A : Table (r+1)) (tab : Slots.At A tb a)
    (cap : A.size=n) (ops pk : ℕ) (cash : Ledger a ops pk) :
    let c := neighborResult B V i
    let l := inserted B V i A
    ∃ b, Physical next a b ∧ SameOutside (nextWrites tb m r n) a b ∧ Frame B V p s vp tb n b ∧ Slots.At l.out tb b ∧
      l.out.size=n ∧ b index.val=((i+1 : ℕ) : ℤ) ∧ b remaining.val=(k : ℤ) ∧
      Ledger b (ops+c.localOps+l.localOps+Walk.lastFee k) (max (max pk c.peak) l.peak) := by
  intro c l
  let pt := pointAt tb (r+1) n
  let cp := scratch tb m (r+1) n
  let dst := Enum.valuesBase cp m r (2^r)
  let D := nextWrites tb m r n
  have th := h.base.data.tableHigh
  have start : tb+n*((r+1)+1)≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have endAt : pt+2*m=cp := rfl
  have room : cp≤dst := by dsimp [dst,Enum.valuesBase,Enum.firstSlot]; omega
  have space : dst≤Enum.past cp m r := Nat.le_add_right ..
  obtain ⟨b,enum,ab,hb,out,len,packed,paid⟩ := child_path h i idx ops pk cash
  have cReg := registersBelow ab (by change 256≤pt; omega)
  have tabB := tab.untouched ab (by
    intro j hj; have mem := Finset.mem_Ico.mp hj; rw [cap] at mem
    have bank : j∉childRegs := fun hit => by have := (show childRegs⊆Face.bankArea by decide) hit; simp [Face.bankArea] at this; omega
    apply Finset.notMem_union.mpr; refine ⟨bank,fun hit => ?_⟩
    have low := (Finset.mem_Ico.mp hit).1; change pt ≤ j at low; omega)
  obtain ⟨e,fold,be,newT,sizeT,meter⟩ := insert_list_path hb A tabB cap i _ _ dst c.out packed (by omega) out len
    ((cReg index (by decide)).trans idx) paid
  have he := hb.keep be (by decide) (fun _ hit => (Finset.mem_Ico.mp hit).1) (by decide)
  have fReg := registersBelow be (by omega)
  have remE := (fReg remaining (by decide)).trans ((cReg remaining (by decide)).trans left)
  have ix : e 209=(i : ℤ) := (fReg index (by decide)).trans ((cReg index (by decide)).trans idx)
  let g := e.update 209 ((i+1 : ℕ) : ℤ)
  have incRun : Physical (op (inc index)) e g := by
    simpa [g,inc,op,one,index,Named.Op.lower,bank,Op.eval,ix,he.base.literals.2.1] using Physical.instruction (inc index) e (by simp [inc,Named.Op.lower])
  have eg : SameOutside {209} e g := (SameOutside.refl _ _).update (by decide : 209∈({209} : Finset ℕ)) _
  obtain ⟨u,tick,gu,remU,bill⟩ := countFee_path remaining k g _ _ (by decide) (by decide) (by decide)
    ((eg _ (by decide)).trans remE) ((eg _ (by decide : 45∉({209} : Finset ℕ))).trans he.base.literals.2.1) (meter.keep eg (by decide) (by decide))
  let F : Finset ℕ := {209,210,216,ctl}
  have eu : SameOutside F e u := (eg.mono (by decide)).trans (gu.mono (by decide))
  have z := Physical.append (xs := [op (inc index)]) (ys := countFee remaining) (incRun.seq (Physical.skip _)) tick
  let feeParts : List Text := [block [inc index,dec remaining],.ifPos remaining .skip (op (inc ledger))]
  have last : Physical (seqs feeParts) e u := z.congr_text (by
    intro pc
    simp [feeParts,countFee,seqs,op,block,lowered,Named.Stmt.lower,fragment_seq,Stmt.size,List.append_assoc,Nat.add_assoc,fragment,locations])
  have body := Physical.append (xs := childParts) (ys := insertList::feeParts) enum (fold.seq last)
  have cf : childRegs∪childHeap tb m r n⊆D := Finset.union_subset_union (by decide : childRegs⊆nextRegs)
    (Finset.Ico_subset_Ico (by change tb≤pt; omega) le_rfl)
  have ff : foldWrites tb (r+1) n⊆D := Finset.union_subset_union (by decide : foldRegs⊆nextRegs)
    (Finset.Ico_subset_Ico le_rfl (by change _≤Enum.past cp m r; omega))
  have uf := eu.mono ((show F⊆nextRegs by decide).trans (Finset.subset_union_left : nextRegs⊆D))
  have hu := he.keep (H := ∅) (eu.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
  exact ⟨_,body,((ab.mono cf).trans (be.mono ff)).trans uf,hu,newT.keep eu (by decide),sizeT,
    (gu _ (by decide)).trans (by simp [g,index]),remU,bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
