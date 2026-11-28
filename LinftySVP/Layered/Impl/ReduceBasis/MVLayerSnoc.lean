import LinftySVP.Layered.Impl.ReduceBasis.MVSliceCopy
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel

def joinParts : List Text := [op (.sub 122 rank one),
  times 116 117 122 (seqs [getZ 118 item 116,setZ joined 116 118]), setZ joined 122 index]
def joinRegs : Finset ℕ := insert 122 vecTemps

theorem join_path {r} (x : Coeff r) (p src n : ℕ) (v : Memory) (high : 257 < p) (atP : v joined.val=(p : ℤ))
    (atX : v item.val=(src : ℤ)) (i : v index.val=(n : ℤ)) (rk : v rank.val=((r+1 : ℕ) : ℤ))
    (lit : Literals v) (vec : CoeffAt v src x) (apart : src=0 ∨ src+r ≤ p ∨ p+r+1 ≤ src) :
    ∃ b, Physical (seqs joinParts) v b ∧ SameOutside (joinRegs ∪ words p (r+1)) v b ∧
      CoeffAt b p (Fin.snoc x (n : ℤ) : Coeff (r+1)) := by
  let a := v.update 122 (r : ℤ)
  have rr : v 161=((r+1 : ℕ) : ℤ) := rk
  have start : Physical (op (.sub 122 rank one)) v a := by
    simpa [a,op,rank,one,Named.Op.lower,bank,Op.eval,rr,lit.2.1] using Physical.instruction (.sub 122 rank one) v (by simp [Named.Op.lower])
  have va : SameOutside {122} v a := (SameOutside.refl _ _).update (by decide : 122∈({122} : Finset ℕ)) _
  have la := local_literals (va.mono (by decide : ({122} : Finset ℕ)⊆locals 123)) lit
  have safe : src=0 ∨ src+r ≤ p ∨ p+r ≤ src := by omega
  obtain ⟨b,copy,ab,first⟩ := prefixCopy_path 122 joined item p src x a high (by decide) (by decide) (by decide)
    ((va _ (by decide)).trans atP) ((va _ (by decide)).trans atX) (by simp [a]) la (vec.bank va (by decide)) safe
  have reg (k : R) (h : 120 ≤ k.val) := outside_cursor high ab k h
  have bp := (reg joined (by decide)).trans ((va _ (by decide)).trans atP)
  have br : b 122=(r : ℤ) := (reg 122 (by decide)).trans (by simp [a])
  have bi := (reg index (by decide)).trans ((va _ (by decide)).trans i)
  obtain ⟨c,last,bc,atLast⟩ := setZ_path joined 122 index b p r n bp br bi (by decide)
  let D := joinRegs ∪ words p (r+1)
  have abD : SameOutside D a b := ab.mono (Finset.union_subset_union (Finset.subset_insert ..) (by
    intro j hj; simp [words] at hj ⊢; omega))
  have bcD : SameOutside D b c := bc.mono (by
    intro j hit; rcases Finset.mem_insert.mp hit with rfl|hit
    · exact Finset.mem_union_left _ (by decide)
    · obtain rfl := Finset.mem_singleton.mp hit
      exact Finset.mem_union_right _ (by simp [words]))
  refine ⟨c,start.seq (copy.seq (last.seq (Physical.skip _))),((va.mono ((show ({122} : Finset ℕ)⊆joinRegs by decide).trans Finset.subset_union_left)).trans abD).trans bcD,
    Or.inr ⟨high,?_⟩⟩
  have coords : ∀ j : Fin r, b (p+j.val)=x j := first.elim (fun h => by omega) And.right
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using atLast
  · have ne : p+i.val≠p+r := by have := i.isLt; omega
    simpa using (bc (p+i.val) (by simp [ne]; omega)).trans (coords i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
