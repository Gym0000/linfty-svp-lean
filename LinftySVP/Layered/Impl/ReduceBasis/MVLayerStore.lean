import LinftySVP.Layered.Impl.ReduceBasis.MVLayerProbe

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def writeSettled : Text := seqs [block [.store Relax.slot one,.add Relax.old Relax.slot one],copyZ Relax.old joined]
def writeRegs := insert 190 vecTemps
def insertResult {m d} (B : Mat m d) (A : Table d) (z : Coeff d) :=
  if Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z) then A.setIfInBounds (C5.parity z) (some (z,false)) else A
def entryFee {m d} (B : Mat m d) (A : Table d) (z : Coeff d) :=
  width B+zwidth z+Relax.priorWidth A[C5.parity z]?.join
def joinedVector {r} (v : Coeff r) (i : ℕ) := (Fin.snoc v (i : ℤ) : Coeff (r+1))

theorem insert_model {m r} (B : Mat m (r+1)) (i : ℕ) (A : Table (r+1)) (v : Coeff r) :
    let z := joinedVector v i
    C5.layerInsert B i A v=C5.arithmetic (entryFee B A z) (insertResult B A z) := by
  intro z
  have read (w : Coeff (r+1)) : (vectorView w).read=w := by funext i; simp [vectorView]
  unfold C5.layerInsert
  simp only [read]
  dsimp only [entryFee,insertResult,Relax.eligible,Relax.better,Relax.priorWidth,z,joinedVector]
  by_cases h : C5.parity (Fin.snoc v (i : ℤ)) < A.size
  · rcases eq : A[C5.parity (Fin.snoc v (i : ℤ))] with _|⟨w,b⟩ <;> simp [h,eq]
  · simp [h,Array.setIfInBounds]

theorem write_path {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d) (j : Fin A.size)
    (source : CoeffAt a dp z) (slot : a Relax.slot.val=(Slots.atIndex tb d j.val : ℤ)) :
    let k := Slots.atIndex tb d j.val
    ∃ u, Physical writeSettled a u ∧ SameOutside (writeRegs∪words k (d+1)) a u ∧ Slots.At (A.setIfInBounds j.val (some (z,false))) tb u := by
  intro k
  have high := h.stored.above
  have low : tb ≤ k := Nat.le_add_right ..
  have small := (Finset.mem_Ico.mp (Slots.member tb j (Nat.le_refl d))).2
  have past : k+1+d ≤ dp := by have := h.tableBelow; omega
  let os : Ops := [.store Relax.slot one,.add Relax.old Relax.slot one]
  let b := evalBlock os a
  have set := Physical.blockRun os a (by simp [os,Named.Op.lower])
  change a 192=(k : ℤ) at slot
  have ab := evalBlock_frame (ops := os) (m := a) (d := ({190,k} : Finset ℕ)) (by
    simp [os,Relax.old,Relax.slot,writesIn,Named.Op.lower,bank,Op.writeAddress,slot])
  have head : b k=1 := by simp [b,os,Relax.old,Relax.slot,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    slot,h.literals.2.1,show k≠190 by omega]
  have dest : b 190=((k+1 : ℕ) : ℤ) := by simp [b,os,Relax.old,Relax.slot,one,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,slot,h.literals.2.1,show 192≠k by omega,show 45≠k by omega]
  have reg (r : R) (notOld : r.val≠190) := ab r.val (by have := r.isLt; simp [notOld]; omega)
  have lit : Literals b := ⟨(reg 44 (by decide)).trans h.literals.1,(reg 45 (by decide)).trans h.literals.2.1,
    (reg 46 (by decide)).trans h.literals.2.2⟩
  have sb := source.untouched ab (by intro i; simp; omega)
  obtain ⟨u,copy,bu,out⟩ := copyZ_path Relax.old joined (k+1) dp z b (by omega) (by decide) (by decide) dest
    ((reg joined (by decide)).trans h.dest) ((reg rank (by decide)).trans h.matrix.columns) lit sb (ReadableDuring.right past)
  have tag := (bu k (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans head
  have au : SameOutside (writeRegs∪words k (d+1)) a u := by
    apply (ab.mono ?_).trans (bu.mono ?_)
    · intro i hit; rcases Finset.mem_insert.mp hit with rfl|e
      · simp [writeRegs]
      · obtain rfl := Finset.mem_singleton.mp e; simp [words,writeRegs]
    · apply Finset.union_subset_union (Finset.subset_insert ..)
      intro i hi; simp [words] at hi ⊢; omega
  exact ⟨_,set.seq (copy.seq (Physical.skip _)),au,h.stored.assign j z false (au.mono (Finset.union_subset_union
    (by decide : writeRegs⊆Face.bankArea) (by rfl))) tag (out.elim (fun h => by omega) And.right)⟩

def commitRegs {m d} (B : Mat m d) (A : Table d) (z : Coeff d) (tb : ℕ) :=
  writeRegs ∪ (if Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z) then words (Slots.atIndex tb d (C5.parity z)) (d+1) else ∅)

theorem commit_path {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d)
    (source : CoeffAt a dp z) (choice : Relax.Decision B 0 (C5.score B 0 z) A tb (C5.parity z) a) :
    ∃ u, Physical (.ifPos Relax.improve writeSettled .skip) a u ∧ SameOutside (commitRegs B A z tb) a u ∧ Slots.At (insertResult B A z) tb u := by
  let k := C5.parity z
  by_cases good : Relax.eligible B 0 (C5.score B 0 z) A k=true
  · have inside : k < A.size := by by_contra hn; simp [Relax.eligible,hn] at good
    obtain ⟨u,st,fr,out⟩ := write_path h z ⟨k,inside⟩ source (choice.location inside)
    have on : 0 < a Relax.improve.val := by rw [choice.improves]; change 0 < (if Relax.eligible B 0 (C5.score B 0 z) A k then (1 : ℤ) else 0); simp [good]
    exact ⟨_,Physical.yes (r := Relax.improve) on st,by simpa [commitRegs,show Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z)=true from good,k] using fr,
      by simpa [insertResult,show Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z)=true from good,k] using out⟩
  · have off : ¬0 < a Relax.improve.val := by rw [choice.improves]; change ¬0 < (if Relax.eligible B 0 (C5.score B 0 z) A k then (1 : ℤ) else 0); simp [good]
    have fr := (SameOutside.refl ({ctl} : Finset ℕ) a).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    exact ⟨_,Physical.no (r := Relax.improve) off (Physical.skip a),fr.mono ((show ({ctl} : Finset ℕ)⊆writeRegs by decide).trans Finset.subset_union_left),
      by simpa [insertResult,show ¬Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z)=true from good] using h.stored.keep fr (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
