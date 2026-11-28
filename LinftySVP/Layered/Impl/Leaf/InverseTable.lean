import LinftySVP.Layered.Impl.Leaf.InversePass

/-! Traverse the inverse cache in row-major order. The physical countdown
and the two indices are part of the deterministic execution. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InverseTable

open Algorithm Structured Model Kit ReduceBasis
open InversePass (Workspace Entry WordBudget)
open Prime.Prepare.Bird (passMax offset_lt)

private def init : Ops := [.const 170 0,.mul 171 27 27]
private def get : Ops := [.ediv 169 170 27,.emod 168 170 27]
private def inc : Ops := [.const 174 1,.add 170 170 174,.sub 171 171 174]
private def body : Text := .seq (block get) (.seq InversePass.code (block inc))
private def loop : Text := .whilePos 171 body
def code : Text := .seq (block init) loop

private def counters : Finset ℕ := {168,169,170,171,174,256}
def writes {w n} (x : Workspace w n) (k : ℕ) :=
  Finset.range 258 ∪
    (cellRange (x.spill+6) (3*(n*n)) ∪ Finset.Ico (x.output+2*k) (x.output+2*(n*n)))

def cellBound (n B : ℕ) :=
  96+14*(n*n)+8*n+(n-1)*(passMax n+3)+30*(2*B+1)

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "table_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    init,get,inc,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem frame_entry {w n} {x : Workspace w n} {A : RationalBasis n} {m u : Memory}
    {d : Finset ℕ} (entry : Entry x A m) (fr : SameOutside d m u)
    (subset : d ⊆ counters) : Entry x A u := by
  have keep (r : ℕ) (h : r ∉ counters) : u r = m r := fr r (fun a => h (subset a))
  refine ⟨(keep 27 (by decide)).trans entry.dimension,(keep 110 (by decide)).trans entry.source,
    (keep 25 (by decide)).trans entry.spill,(keep 66 (by decide)).trans entry.den,
    (keep 159 (by decide)).trans entry.det,(keep 167 (by decide)).trans entry.output,
    (keep 4 (by decide)).trans entry.two,?_⟩
  intro i hi
  have lo := x.sourceLow
  exact (keep _ (by simp [counters]; omega)).trans (entry.data i hi)

private theorem start_path {w n} {x : Workspace w n} {A : RationalBasis n} {m : Memory}
    (ready : Entry x A m) :
    let u := evalBlock init m
    Steps w (block init) m u 2 ∧ SameOutside counters m u ∧ u 170 = 0 ∧ u 171 = (n*n : ℕ) := by
  have top := x.outputEnd
  have low := x.outputLow
  have source := x.sourceLow
  have before := x.sourceEnd
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have nw := address_word (w := w) (addr := n) (by have := Nat.le_mul_self n; omega)
  have dim := ready.dimension
  refine ⟨Steps.block _ (by table_eval),evalBlock_frame (by unfold counters; table_eval),?_,?_⟩ <;> table_eval

private theorem read_path {w : Window} {m : Memory} {n k : ℕ}
    (d : m 27 = n) (v : m 170 = k) (kp : k<n*n) (room : 256 < w.hi)
    (fit : n*n ≤ w.hi) :
    let u := evalBlock get m
    Steps w (block get) m u 2 ∧ SameOutside {168,169} m u ∧
      u 168 = (k%n : ℕ) ∧ u 169 = (k/n : ℕ) := by
  have nw := address_word (w := w) (addr := n) ((Nat.le_mul_self n).trans fit)
  have kw := address_word (w := w) (addr := k) (kp.le.trans fit)
  refine ⟨Steps.block _ (by table_eval),evalBlock_frame (by table_eval),?_,?_⟩ <;> table_eval

private theorem tick {w : Window} {m : Memory} {k r : ℕ}
    (idx : m 170 = k) (count : m 171 = (r+1 : ℕ))
    (room : 256 < w.hi) (small : k ≤ w.hi) (large : r+1 ≤ w.hi) :
    let u := evalBlock inc m
    Steps w (block inc) m u 3 ∧ SameOutside counters m u ∧ u 170 = (k+1 : ℕ) ∧ u 171 = (r : ℕ) := by
  have kw := address_word small
  have rw := address_word large
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have v₁ : (k : ℤ)+1 = (k+1 : ℕ) := by omega
  refine ⟨Steps.block _ (by table_eval),evalBlock_frame (by unfold counters; table_eval),?_,?_⟩ <;> table_eval

private theorem src_bound {w n} (x : Workspace w n) : n*n ≤ w.hi := by
  have := x.outputEnd
  omega

private theorem room {w n} (x : Workspace w n) : 256 < w.hi := by
  have := x.sourceLow
  have := x.sourceEnd
  have := x.outputLow
  have := x.outputEnd
  omega

private theorem covered {w n} (x : Workspace w n) (i j : Fin n) :
    x.changes i j ⊆ writes x (i.val*n+j.val) := by
  have inside := offset_lt i.isLt j.isLt
  intro r hr
  simp only [Workspace.changes,Workspace.atIndex,writes,cellRange,Finset.mem_Ico,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton] at hr ⊢
  rcases hr with (h|h)|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inr (by omega))

private theorem truncate {w n} (x : Workspace w n) (p q : ℕ) (le : p ≤ q) :
    writes x q ⊆ writes x p := by
  intro i hi
  simp only [writes,cellRange,Finset.mem_Ico,Finset.mem_union] at hi ⊢
  rcases hi with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by omega))

private theorem writes_skip {w n} (x : Workspace w n) (i j : Fin n) (k : ℕ)
    (next : i.val*n+j.val < k) :
    x.atIndex i j ∉ writes x k ∧ x.atIndex i j+1 ∉ writes x k := by
  have room := x.outputLow
  have lo := x.sourceLow
  have endSrc := x.sourceEnd
  unfold writes Workspace.atIndex cellRange
  simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_range,not_or,not_lt]
  omega

private theorem step {w n} (x : Workspace w n) {A : RationalBasis n} {U B : ℕ} {m : Memory}
    (ready : Entry x A m) (word : WordBudget w A U B) {k r : ℕ} (kEq : k+(r+1)=n*n)
    (index : m 170 = k) (left : m 171 = (r+1 : ℕ)) (hn : 0<n) :
    ∃ u s, Steps w body m u s ∧ s ≤ cellBound n B ∧ SameOutside (writes x k) m u ∧
      Entry x A u ∧ u 170 = (k+1 : ℕ) ∧ u 171 = r ∧
      ∀ i j : Fin n, i.val*n+j.val=k → Rational.Pair u (x.atIndex i j) (rationalInverse A i j) := by
  have small : k<n*n := by omega
  let i : Fin n := ⟨k/n,(Nat.div_lt_iff_lt_mul hn).mpr small⟩
  let j : Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  have rank : i.val*n+j.val=k := by
    dsimp [i,j]
    rw [Nat.mul_comm (k/n) n,Nat.add_comm,Nat.mod_add_div]
  obtain ⟨prep,pf,readJ,readI⟩ := read_path ready.dimension index small (room x) (src_bound x)
  let v := evalBlock get m
  have ctx := frame_entry ready pf (by decide)
  obtain ⟨s,y,compute,cb,sf,live,out,keep170,keep171⟩ := InversePass.path x ctx word i j readI readJ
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
    frame_entry live lf Finset.Subset.rfl,kOut,rOut,?_⟩
  · unfold cellBound
    omega
  · intro i' j' same
    have eq : Fin.mkDivMod i' j' = Fin.mkDivMod i j := by
      apply Fin.ext
      simpa [Fin.mkDivMod,Nat.mul_comm,Nat.add_comm] using same.trans rank.symm
    have eqI := congrArg Fin.divNat eq
    have eqJ := congrArg Fin.modNat eq
    rw [Fin.divNat_mkDivMod,Fin.divNat_mkDivMod] at eqI
    rw [Fin.modNat_mkDivMod,Fin.modNat_mkDivMod] at eqJ
    subst i' j'
    exact lastPair

private theorem walk {w n} (x : Workspace w n) {A : RationalBasis n} {U B : ℕ}
    (word : WordBudget w A U B) (hn : 0<n) (r : ℕ) {k : ℕ} {m : Memory}
    (eq : k+r=n*n) (entry : Entry x A m) (index : m 170 = k) (more : m 171 = r) :
    ∃ u s, Steps w loop m u s ∧ s ≤ 3+r*(cellBound n B+3) ∧
      SameOutside (writes x k) m u ∧
      ∀ i j : Fin n, k ≤ i.val*n+j.val → Rational.Pair u (x.atIndex i j) (rationalInverse A i j) := by
  have bank : ctl < w.hi := room x
  induction r generalizing m k with
  | zero =>
    have hx : ¬0 < m 171 := by rw [more]; decide
    have width : bits (m 171) ≤ (w.env 0).width := by rw [more]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone hx bank width,by simp,(SameOutside.refl _ _).update
      (Finset.mem_union_left _ (by decide : ctl ∈ Finset.range 258)) 1,?_⟩
    intro i j hi
    have hb := offset_lt i.isLt j.isLt
    omega
  | succ r ih =>
    obtain ⟨t,s,stepPath,sb,frame,pre,k',r',value⟩ := step x entry word eq index more hn
    let v := t.update ctl 1
    have transfer : SameOutside counters t v := (SameOutside.refl _ _).update (by decide) 1
    have keep (r : ℕ) (hr : r ≠ ctl) : v r = t r := by simp [v,Finsupp.update_apply,hr]
    have count := (keep 171 (by decide)).trans r'
    have ind := (keep 170 (by decide)).trans k'
    obtain ⟨u,q,rest,qb,post,full⟩ := ih (by omega) (frame_entry pre transfer Finset.Subset.rfl) ind count
    have c : ctl ∈ writes x k := Finset.mem_union_left _ (by decide : ctl ∈ Finset.range 258)
    have active : 0 < m 171 := by rw [more]; positivity
    have wide : bits (m 171) ≤ (w.env 0).width := more ▸ address_word (show r+1 ≤ w.hi by have := src_bound x; omega)
    refine ⟨u,1+s+2+q,Steps.whileMore active bank wide stepPath rest,?_ ,
      (frame.update c 1).trans (post.mono (truncate x k (k+1) (by omega))),?_⟩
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

theorem path {w n} (x : Workspace w n) {A : RationalBasis n} {U B : ℕ} {m : Memory}
    (ready : Entry x A m) (word : WordBudget w A U B) (hn : 0<n) :
    ∃ u s, Steps w code m u s ∧ s ≤ 5+(n*n)*(cellBound n B+3) ∧ SameOutside (writes x 0) m u ∧
      ∀ i j : Fin n, Rational.Pair u (x.atIndex i j) (rationalInverse A i j) := by
  obtain ⟨first,ff,k,r⟩ := start_path ready
  have fit : counters ⊆ writes x 0 := by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [counters] at hv; omega))
  obtain ⟨u,s,runs,bound,frame,out⟩ := walk x word hn (n*n) (by simp)
    (frame_entry ready ff Finset.Subset.rfl) k r
  exact ⟨u,2+s,first.seq runs,by omega,(ff.mono fit).trans frame,
    fun i j => out i j (Nat.zero_le _)⟩

end LinftySVP.Layered.Main.Impl.Leaf.InverseTable
