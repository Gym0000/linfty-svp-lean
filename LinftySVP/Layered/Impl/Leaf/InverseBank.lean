import LinftySVP.Layered.Impl.Leaf.Control
import LinftySVP.Layered.Impl.Leaf.InverseTable

/-! Preserve the packet ABI through the same inverse table traversal. -/

noncomputable section

namespace LeafInverseTablePrivate
open private start_path from LinftySVP.Layered.Impl.Leaf.InverseTable
abbrev start := @start_path
end LeafInverseTablePrivate

namespace LinftySVP.Layered.Main.Impl.Leaf.InverseBank

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open InversePass (Workspace Entry WordBudget)
open InverseTable (cellBound writes)
open Prime.Prepare.Bird (magnitude outerRegs workSet passMax offset_lt)
open private get inc body loop counters frame_entry read_path tick src_bound room
  truncate writes_skip from LinftySVP.Layered.Impl.Leaf.InverseTable
open private covered from LinftySVP.Layered.Impl.Leaf.InverseTable


theorem pass (x : Workspace w n) {A : RationalBasis n} {m : Memory} {B U : ℕ}
    (inData : Entry x A m) (word : WordBudget w A U B) (i j : Fin n)
    (atI : m 169 = i.val) (atJ : m 168 = j.val) :
    ∃ u k, Steps w InversePass.code m u k ∧
      k ≤ 88+14*(n*n)+8*n+(n-1)*(passMax n+3)+30*(2*B+1) ∧
      SameOutside (x.changes i j) m u ∧ Entry x A u ∧
      Rational.Pair u (x.atIndex i j) (rationalInverse A i j) ∧ u 170 = m 170 ∧ u 171 = m 171 ∧
      (∀ r ∈ Control.bankABI, u r = m r) := by
  apply InversePass.path_with_bank x inData word i j atI atJ Control.bankABI
  intro r hr
  simp only [Control.bankABI,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> decide

private theorem step {w n} (x : Workspace w n) {A : RationalBasis n} {U B : ℕ} {m : Memory}
    (ready : Entry x A m) (word : WordBudget w A U B) {k r : ℕ} (kEq : k+(r+1)=n*n)
    (index : m 170 = k) (left : m 171 = (r+1 : ℕ)) (hn : 0<n) :
    ∃ u s, Steps w body m u s ∧ s ≤ cellBound n B ∧ SameOutside (writes x k) m u ∧
      Entry x A u ∧ u 170 = (k+1 : ℕ) ∧ u 171 = r ∧
      (∀ i j : Fin n, i.val*n+j.val=k → Rational.Pair u (x.atIndex i j) (rationalInverse A i j)) ∧ (∀ r ∈ Control.bankABI, u r = m r) := by
  have small : k<n*n := by omega
  let i : Fin n := ⟨k/n,(Nat.div_lt_iff_lt_mul hn).mpr small⟩
  let j : Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  have rank : i.val*n+j.val=k := by
    dsimp [i,j]
    rw [Nat.mul_comm (k/n) n,Nat.add_comm,Nat.mod_add_div]
  obtain ⟨prep,pf,readJ,readI⟩ := read_path ready.dimension index small (room x) (src_bound x)
  let v := evalBlock get m
  have ctx := frame_entry ready pf (by decide)
  obtain ⟨s,y,compute,cb,sf,live,out,keep170,keep171,bank⟩ := pass x ctx word i j readI readJ
  have kset : k = i.val*n+j.val := rank.symm
  have k' := keep170.trans ((pf 170 (by decide)).trans index)
  have r' := keep171.trans ((pf 171 (by decide)).trans left)
  obtain ⟨last,lf,kOut,rOut⟩ := tick k' r' (room x) (small.le.trans (src_bound x))
    ((by omega : r+1 ≤ n*n).trans (src_bound x))
  have dest : 257 < x.atIndex i j := by
    have := x.sourceLow; have := x.sourceEnd; have := x.outputLow
    unfold Workspace.atIndex
    omega
  have pack : counters ⊆ writes x k := by
    intro d hd
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [counters] at hd; omega))
  have sf' : SameOutside (writes x k) v s := sf.mono (rank ▸ covered x i j)
  have lastPair : Rational.Pair (evalBlock inc s) (x.atIndex i j) (rationalInverse A i j) := by
    exact ⟨(lf _ (by simp [counters]; omega)).trans out.num,(lf _ (by simp [counters]; omega)).trans out.den⟩
  refine ⟨_,2+(y+3),prep.seq (compute.seq last),?_,((pf.mono ((by decide : ({168,169} : Finset ℕ) ⊆ counters).trans pack)).trans sf').trans (lf.mono pack),
    frame_entry live lf Finset.Subset.rfl,kOut,rOut,?_,?_⟩
  · unfold cellBound
    omega
  · intro i' j' same
    have ni : i'.val < n := i'.isLt
    have nj : j'.val < n := j'.isLt
    have eq : Fin.mkDivMod i' j' = Fin.mkDivMod i j := by
      apply Fin.ext
      simpa [Fin.mkDivMod,Nat.mul_comm,Nat.add_comm] using same.trans rank.symm
    have eqI := congrArg Fin.divNat eq
    have eqJ := congrArg Fin.modNat eq
    rw [Fin.divNat_mkDivMod,Fin.divNat_mkDivMod] at eqI
    rw [Fin.modNat_mkDivMod,Fin.modNat_mkDivMod] at eqJ
    subst i' j'
    exact lastPair

  · have keep (r : ℕ) (hr : r ∈ Control.bankABI) : r ∉ counters := (fun h => Finset.disjoint_left.mp (by decide : Disjoint Control.bankABI counters) hr h)
    intro r hr
    have getRegs : ({168,169} : Finset ℕ) ⊆ counters := by decide
    exact ((lf r (keep r hr)).trans (bank r hr)).trans (pf r (fun h => keep r hr (getRegs h)))

private theorem walk {w n} (x : Workspace w n) {A : RationalBasis n} {U B : ℕ}
    (word : WordBudget w A U B) (hn : 0<n) (r : ℕ) {k : ℕ} {m : Memory}
    (eq : k+r=n*n) (entry : Entry x A m) (index : m 170 = k) (more : m 171 = r) :
    ∃ u s, Steps w loop m u s ∧ s ≤ 3+r*(cellBound n B+3) ∧
      SameOutside (writes x k) m u ∧
      (∀ i j : Fin n, k ≤ i.val*n+j.val → Rational.Pair u (x.atIndex i j) (rationalInverse A i j)) ∧
      (∀ r ∈ Control.bankABI, u r = m r) := by
  have bank : ctl < w.hi := room x
  have own : ctl ∈ counters := by decide
  induction r generalizing m k with
  | zero =>
    have hx : ¬0 < m 171 := by rw [more]; decide
    have width : bits (m 171) ≤ (w.env 0).width := by rw [more]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone hx bank width,by simp,(SameOutside.refl _ _).update
      (Finset.mem_union_left _ (by decide : ctl ∈ Finset.range 258)) 1,?_,?_⟩
    · intro i j hi
      have hb := offset_lt i.isLt j.isLt
      omega
    · intro a ha
      have no : a ≠ ctl := fun h => (by decide : ctl ∉ Control.bankABI) (h ▸ ha)
      simp [Finsupp.update_apply,no]
  | succ r ih =>
    obtain ⟨t,s,stepPath,sb,frame,pre,k',r',value,bankKeep⟩ := step x entry word eq index more hn
    let v := t.update ctl 1
    have transfer : SameOutside counters t v := (SameOutside.refl _ _).update own 1
    have keep (r : ℕ) (hr : r ≠ ctl) : v r = t r := by simp [v,Finsupp.update_apply,hr]
    have count := (keep 171 (by decide)).trans r'
    have ind := (keep 170 (by decide)).trans k'
    obtain ⟨u,q,rest,qb,post,full,bankRest⟩ := ih (by omega) (frame_entry pre transfer Finset.Subset.rfl) ind count
    have c : ctl ∈ writes x k := Finset.mem_union_left _ (by decide : ctl ∈ Finset.range 258)
    have active : 0 < m 171 := by rw [more]; positivity
    have wide : bits (m 171) ≤ (w.env 0).width := more ▸ address_word (show r+1 ≤ w.hi by have := src_bound x; omega)
    refine ⟨u,1+s+2+q,Steps.whileMore active bank wide stepPath rest,?_ ,
      (frame.update c 1).trans (post.mono (truncate x k (k+1) (by omega))),?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro i j le
      by_cases same : i.val*n+j.val=k
      · have used := value i j same
        have at' := writes_skip x i j (k+1) (by omega)
        have low := x.sourceLow; have input := x.sourceEnd; have output := x.outputLow
        have ctlEq : ctl=256 := rfl
        have high : 257 < x.atIndex i j := by unfold Workspace.atIndex; omega
        exact ⟨(post _ at'.1).trans ((keep _ (by omega)).trans used.num),
          (post _ at'.2).trans ((keep _ (by omega)).trans used.den)⟩
      · exact full i j (by omega)
    · intro a ha
      have no : a ≠ ctl := fun h => (by decide : ctl ∉ Control.bankABI) (h ▸ ha)
      exact ((bankRest a ha).trans (keep a no)).trans (bankKeep a ha)

theorem table {w n} (x : Workspace w n) {A : RationalBasis n} {U B : ℕ} {m : Memory}
    (ready : Entry x A m) (word : WordBudget w A U B) (hn : 0<n) :
    ∃ u s, Steps w InverseTable.code m u s ∧ s ≤ 5+(n*n)*(cellBound n B+3) ∧ SameOutside (writes x 0) m u ∧
      (∀ i j : Fin n, Rational.Pair u (x.atIndex i j) (rationalInverse A i j)) ∧
      (∀ r ∈ Control.bankABI, u r = m r) := by
  obtain ⟨first,ff,k,r⟩ := LeafInverseTablePrivate.start ready
  have fit : counters ⊆ writes x 0 := by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [counters] at hv; omega))
  obtain ⟨u,s,runs,bound,frame,out,bank⟩ := walk x word hn (n*n) (by simp)
    (frame_entry ready ff Finset.Subset.rfl) k r
  refine ⟨u,2+s,first.seq runs,by omega,(ff.mono fit).trans frame,
    (fun i j => out i j (Nat.zero_le _)),?_⟩
  intro r hr
  exact (bank r hr).trans (ff r (fun h => Finset.disjoint_left.mp (by decide : Disjoint Control.bankABI counters) hr h))

end LinftySVP.Layered.Main.Impl.Leaf.InverseBank
