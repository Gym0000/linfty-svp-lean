import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReps
import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertion
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertItem

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

noncomputable def insertSteps {m r} (B : Mat m (r+1)) (A : Table (r+1)) (i ops pk : ℕ) (L : List (Coeff r)) :=
  let fees := fun j : Fin L.length =>
    (C5.layerInsert B i (Layer.insertPrefix B i L A ops pk j.val).out L[j]).work/4-13
  SlideMeasure.cost L.length (3+Finset.univ.sup fees)

noncomputable def insertWords {m r} (B : Mat m (r+1)) (A : Table (r+1)) (i ops pk : ℕ) (L : List (Coeff r)) :=
  let words := fun j : Fin L.length =>
    let s := Layer.insertPrefix B i L A ops pk j.val
    itemWords B s.out i L[j] s.localOps s.peak
  max (max 1 (max L.length.size (r+1).size)) (Finset.univ.sup words)

/-- Insertion at a caller-selected top. Only the address contribution to
the width depends on where the parent and input list are placed. -/
theorem insertListV3 {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n : ℕ)
    (A : Table (r+1)) (i ops pk lp : ℕ) (L : List (Coeff r)) (cap : A.size=n)
    (safe : Layer.pointAt tb (r+1) n≤lp) (T : ℕ) (bank : 257≤T) (hm : m≤T) (hd : r+1≤T) (stride : s≤T)
    (listEnd : lp+L.length*r≤T) :
    FragmentIn Layer.insertList (Layer.foldWrites tb (r+1) n)
      (fun a => Layer.Frame B V p s vp tb n a ∧ Slots.At A tb a ∧ Packed a lp L ∧ a Layer.list.val=(lp:ℤ) ∧
        a Layer.number.val=(L.length:ℤ) ∧ a Layer.index.val=(i:ℤ) ∧ Ledger a ops pk)
      (fun b => let result := L.foldlM (C5.layerInsert B i) A
        Slots.At result.out tb b ∧ result.out.size=n ∧ Ledger b (ops+result.localOps) (max pk result.peak))
      ⟨insertSteps B A i ops pk L,T,insertWords B A i ops pk L+addressBits T⟩ := by
  by_cases bef : ∀ (a : Fin m) (b : Fin (r+1)), p+a.val*s+2*b.val+1<tb
  swap; · exact fun _ _ a h => False.elim (bef h.1.base.data.before)
  let dp := Layer.joinedAt tb (r+1) n
  let S := Layer.insertPrefix B i L A ops pk
  let budgets := fun j : Fin L.length => itemBudget T B (S j.val).out i L[j] (S j.val).localOps (S j.val).peak
  have dest : dp+(r+1)≤lp := safe
  have base : tb≤dp := Nat.le_add_right ..
  have room : ScoreRoom m (r+1) p s dp T :=
    ⟨bank,hm,hd,stride,fun a b => by have := bef a b; omega,Or.inr (by omega)⟩
  have each (j : Fin L.length) :
      let z := S j.val
      ∃ E : Finset ℕ, FragmentIn Layer.insertBody E
        (fun v => Layer.TableInput B z.out p s tb dp v ∧ v Layer.item.val=((lp+j.val*r:ℕ):ℤ) ∧ v Layer.index.val=(i:ℤ) ∧
          CoeffAt v (lp+j.val*r) L[j] ∧ Ledger v z.localOps z.peak) (fun _ => True) (budgets j) := by
    have e := Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at e
    have f := insertItemIn (tb := tb) B (S j.val).out i L[j] (S j.val).localOps (S j.val).peak room (by omega)
      (Or.inr (by omega : lp+j.val*r+r ≤ T)) (Or.inr (Or.inr (by omega)))
    exact ⟨_,f.weaken (fun _ => id) (fun _ _ => True.intro)⟩
  have full := insertListIn B V p s vp tb n A i ops pk lp L cap safe budgets each
  apply full.widen (B := ⟨insertSteps B A i ops pk L,T,insertWords B A i ops pk L+addressBits T⟩)
  · exact le_rfl
  · change max 257 (Finset.univ.sup (fun _ : Fin L.length => T)) ≤ T
    exact max_le bank (Finset.sup_le (fun _ _ => le_rfl))
  · let W := insertWords B A i ops pk L
    have num : max 1 (max L.length.size (r+1).size)≤W := le_max_left ..
    have atT : (lp+L.length*r).size≤T.size := Nat.size_le_size listEnd
    change max (max 1 (max L.length.size (max (r+1).size (lp+L.length*r).size)))
      (Finset.univ.sup (fun j => (budgets j).width)) ≤ W+T.size
    apply max_le (by omega)
    apply Finset.sup_le
    intro j _
    let g := fun j : Fin L.length => itemWords B (S j.val).out i L[j] (S j.val).localOps (S j.val).peak
    have le : g j ≤ W := (Finset.le_sup (s := Finset.univ) (f := g) (Finset.mem_univ j)).trans (le_max_right ..)
    exact Nat.add_le_add_right le _

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
