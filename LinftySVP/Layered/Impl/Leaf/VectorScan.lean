import LinftySVP.Layered.Impl.Leaf.Control
import LinftySVP.Layered.Impl.Leaf.Wire
import LinftySVP.Layered.Impl.Leaf.Projection
import LinftySVP.Layered.Impl.Merge.Words

/-! Generate a contiguous vector of canonical pairs by writing one coordinate
at a time. Each row sees the physical cursor and its initialized inputs. -/

noncomputable section

namespace LeafInverseVectorPrivate
open private append_words stored_pair from LinftySVP.Layered.Impl.Leaf.Wire
abbrev split := @append_words
abbrev pair := @stored_pair
end LeafInverseVectorPrivate

namespace LinftySVP.Layered.Main.Impl.Leaf.VectorScan

set_option maxRecDepth 8192

open Algorithm Structured Model Kit ReduceBasis

def vec (p : ℕ) : DotProduct.View := ⟨p,2⟩
def cells (p n : ℕ) := Finset.Ico p (p+2*n)
def scratch : Finset ℕ := Finset.Ico 10 191 ∪ {ctl}
theorem scratch_bank {r : ℕ} (h : r ∈ scratch) : r < 258 := by
  simp [scratch,Finset.mem_Ico,show ctl = 256 from rfl] at h
  omega
def rowWrites (p : ℕ) := scratch ∪ ({p,p+1} : Finset ℕ)
def writes (p n : ℕ) := scratch ∪ cells p n

theorem keep {m u : Memory} {p : ℕ} {x : ℚ} {f : Finset ℕ}
    (h : SameOutside f m u) (num : p ∉ f) (den : p+1 ∉ f) (data : Rational.Pair m p x) :
    Rational.Pair u p x :=
  ⟨(h _ num).trans data.num, (h _ den).trans data.den⟩

theorem pair_at {p n : ℕ} (i : Fin n) : (vec p).atIndex i.val ∈ cells p n ∧
    (vec p).atIndex i.val + 1 ∈ cells p n := by
  have := i.isLt
  simp [vec,DotProduct.View.atIndex,cells,Finset.mem_Ico]
  omega

theorem fits {w : Window} {p n : ℕ} (low : 257 < p) (high : p+2*n ≤ w.hi) :
    (vec p).fits w n := by
  refine ⟨low,by change 2 ≤ w.hi; omega,?_⟩
  intro i
  exact ((Finset.mem_Ico.mp (pair_at (p := p) i).2).2).trans_le high

theorem stores_of_words {m : Memory} {p n : ℕ} {v : Vec n}
    (h : Copy.Stored m p (wordsV v)) : (vec p).stores m v := by
  have aux : ∀ (xs : List ℚ) (i : ℕ) (hi : i < xs.length) (base : ℕ),
      Copy.Stored m base ((xs.map wordsQ).flatten) →
        Rational.Pair m (base+i*2) xs[i] := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro i hi base eq
      obtain ⟨head,tail⟩ := LeafInverseVectorPrivate.split eq
      cases i with
      | zero => exact LeafInverseVectorPrivate.pair head
      | succ i =>
        simpa [wordsQ,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ih i (by simpa using hi) (base+(wordsQ x).length) tail
  intro i
  have h' : Copy.Stored m p (((List.ofFn v).map wordsQ).flatten) := by
    simpa [wordsV,List.map_ofFn,Function.comp_def] using h
  simpa [vec,DotProduct.View.atIndex] using
    aux (List.ofFn v) i.val (by simpa using i.isLt) p h'

theorem words_of_stores {m : Memory} {p n : ℕ} {v : Vec n}
    (h : (vec p).stores m v) : Copy.Stored m p (wordsV v) := by
  have aux : ∀ (xs : List ℚ) (base : ℕ),
      (∀ (j : ℕ) (hj : j < xs.length), Rational.Pair m (base+j*2) xs[j]) →
      Copy.Stored m base ((xs.map wordsQ).flatten) := by
    intro xs
    induction xs with
    | nil => intro base hs i hi; simp at hi
    | cons x xs ih =>
      intro base input i hi
      simp only [List.map_cons,List.flatten_cons] at hi ⊢
      have head : Rational.Pair m base x := by
        exact (show Rational.Pair m (base+0*2) x from input 0 (by simp))
      have count : (wordsQ x).length = 2 := rfl
      by_cases small : i < (wordsQ x).length
      · rw [List.getElem_append_left small]
        have ds : i = 0 ∨ i = 1 := by omega
        rcases ds with rfl|rfl
        · simpa [wordsQ] using head.num
        · simpa [wordsQ] using head.den
      · rw [List.getElem_append_right (by omega)]
        have hd : i-2 < ((xs.map wordsQ).flatten).length := by simpa [count] using
          (show i-(wordsQ x).length < ((xs.map wordsQ).flatten).length from by
            simp only [List.length_append] at hi; omega)
        have rest : ∀ (j : ℕ) (hj : j < xs.length), Rational.Pair m (base+2+j*2) xs[j] := by
          intro j hj
          have step := input (j+1) (by simpa using hj)
          simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step
        change m (base+i) = ((xs.map wordsQ).flatten)[i-2]'hd
        rw [show base+i = base+2+(i-2) by omega]
        exact ih (base+2) rest (i-2) hd
  have rest := aux (List.ofFn v) p (fun j hj => by
    simpa [vec,DotProduct.View.atIndex] using h ⟨j,(by simpa using hj)⟩)
  simpa [wordsV,List.map_ofFn,Function.comp_def] using rest

private abbrev init : Ops := [.const 176 0,.const 177 1,.add 175 27 176]
private abbrev advance : Ops := [.add 176 176 177,.sub 175 175 177]

def code (row : Text) : Text := .seq (block init) (.whilePos 175 (.seq row (block advance)))

private theorem init_path {w : Window} {m : Memory} {n : ℕ}
    (dim : m 27 = n) (size : n ≤ w.hi) (room : ctl < w.hi) :
    let u := evalBlock init m
    Steps w (block init) m u 3 ∧ SameOutside {175,176,177} m u ∧
      u 175 = n ∧ u 176 = 0 ∧ u 177 = 1 := by
  have wn : addressBits n ≤ (w.env 0).width := address_word size
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := address_word (addr := 1) (by change 256 < w.hi at room; omega)
  have zero : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have clear : 177 < w.hi := by change 256 < w.hi at room; omega
  have safe : safeBlock w init m := by
    simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,dim,wn,w1,zero] <;> omega
  have write : writesIn ({175,176,177} : Finset ℕ) init m := by
    simp [writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ safe,evalBlock_frame write,by
    simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim]⟩

private theorem advance_path {w : Window} {m : Memory} {i j : ℕ}
    (index : m 176 = i) (left : m 175 = (j+1 : ℕ)) (one : m 177 = 1)
    (iFit : i ≤ w.hi) (jFit : j+1 ≤ w.hi) (room : ctl < w.hi) :
    let u := evalBlock advance m
    Steps w (block advance) m u 2 ∧ SameOutside {175,176} m u ∧
      u 175 = j ∧ u 176 = (i+1 : ℕ) := by
  have wi : addressBits i ≤ (w.env 0).width := address_word iFit
  have wj : bits ((j:ℤ)+1) ≤ (w.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word jFit
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := address_word (addr := 1) (by change 256 < w.hi at room; omega)
  have sub : ((j+1 : ℕ) : ℤ)-1 = j := by omega
  have add : (i : ℤ)+1 = (i+1 : ℕ) := by omega
  have safe : safeBlock w advance m := by
    simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,index,left,one,wi,wj,w1] <;> (change 256 < w.hi at room; omega)
  have write : writesIn ({175,176} : Finset ℕ) advance m := by
    simp [writesIn,Named.Op.lower,bank,Op.writeAddress]
  have addr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  simp only [advance,evalBlock,Named.Op.lower,addr,Op.eval,Finsupp.update_apply,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_true,ite_false,one,left,index,sub,add, and_self]

private structure Cursor {n : ℕ} (v : Vec n) (p : ℕ) (I : ℕ → Memory → Prop)
    (i : ℕ) (m : Memory) : Prop where
  ctx : I i m
  index : m 176 = i
  unit : m 177 = 1
  sum : m 175 = (n-i : ℕ)
  written : ∀ j : Fin n, j.val < i → Rational.Pair m ((vec p).atIndex j.val) (v j)

/-- The row contract accounts for the single pair written at the physical
coordinate. Cursor updates and the compiler's transfers are included. -/
theorem path {w : Window} {m : Memory} {row : Text} {p n B : ℕ} {v : Vec n}
    (I : ℕ → Memory → Prop) (start : I 0 m) (dim : m 27 = n)
    (low : 257 < p) (outRoom : p+2*n ≤ w.hi)
    (stable : ∀ i m u, I i m → SameOutside {175,176,177,ctl} m u → I i u)
    (cell : ∀ i : Fin n, ∀ m, I i.val m → m 176 = i.val → m 177 = 1 →
      ∃ u k, Steps w row m u k ∧ k ≤ B ∧ SameOutside (rowWrites ((vec p).atIndex i.val)) m u ∧
        I (i.val+1) u ∧ u 175 = m 175 ∧ u 176 = m 176 ∧ u 177 = 1 ∧
        Rational.Pair u ((vec p).atIndex i.val) (v i)) :
    ∃ u k, Steps w (code row) m u k ∧ k ≤ 6+n*(B+5) ∧ SameOutside (writes p n) m u ∧
      I n u ∧ (vec p).stores u v := by
  have room : ctl < w.hi := by change 256 < w.hi; omega
  obtain ⟨head,hf,left,index,one⟩ := init_path dim (by omega) room
  let t := evalBlock init m
  have osc : ctl ∈ writes p n := Finset.mem_union_left _ (by decide)
  have temp : ({175,176,177,ctl} : Finset ℕ) ⊆ writes p n :=
    (by decide : {175,176,177,ctl} ⊆ scratch).trans Finset.subset_union_left
  have iFrame : ({175,176,177} : Finset ℕ) ⊆ {175,176,177,ctl} := by decide
  have nextFrame : ({175,176} : Finset ℕ) ⊆ {175,176,177,ctl} := by decide
  have move (i : ℕ) (m : Memory) (ctx : Cursor v p I i m) :
      Cursor v p I i (m.update ctl 1) := by
    refine ⟨stable i m _ ctx.ctx ((SameOutside.refl _ _).update (by decide) 1),?_,?_,?_,?_⟩
    · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using ctx.index
    · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using ctx.unit
    · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using ctx.sum
    · intro j hj
      have atP := pair_at (p := p) j
      have high := (Finset.mem_Ico.mp atP.1).1
      have apart : (vec p).atIndex j.val ≠ ctl := by change (vec p).atIndex j.val ≠ 256; omega
      have sep : (vec p).atIndex j.val+1 ≠ ctl := by change _ ≠ 256; omega
      let q := ctx.written j hj
      exact ⟨by simpa [Finsupp.update_apply,apart] using q.num,by simpa [Finsupp.update_apply,sep] using q.den⟩
  have rowStep (i j : ℕ) (m : Memory) (h : Cursor v p I i m) (jEq : m 175 = (j+1 : ℕ)) :
      ∃ u k, Steps w (.seq row (block advance)) m u k ∧ k ≤ B+2 ∧
        SameOutside (writes p n) m u ∧ Cursor v p I (i+1) u ∧ u 175 = j := by
    have hi : i < n := by have := h.sum; omega
    let a : Fin n := ⟨i,hi⟩
    obtain ⟨u,k,phys,kb,fr,ctx,sameLeft,sameIndex,unit,result⟩ := cell a m h.ctx h.index h.unit
    obtain ⟨last,lf,lft,idx⟩ := advance_path (sameIndex.trans h.index) (sameLeft.trans jEq) unit
      (hi.le.trans (by omega)) (by have := h.sum; omega) room
    have rs : rowWrites ((vec p).atIndex a.val) ⊆ writes p n := by
      have pair := pair_at (p := p) a
      simp [rowWrites,writes,Finset.union_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Or.inr pair.1,Or.inr pair.2⟩
    have tail (q : ℕ) (h : p ≤ q) : q ∉ ({175,176} : Finset ℕ) := by simp; omega
    refine ⟨_,k+2,phys.seq last,by omega,(fr.mono rs).trans (lf.mono (nextFrame.trans temp)),
      ⟨stable _ _ _ ctx (lf.mono nextFrame),idx,(lf 177 (by decide)).trans unit,by
        rw [lft]; congr 1; have := h.sum; omega,?_⟩,lft⟩
    intro l hl
    have atL := pair_at (p := p) l
    have below := (Finset.mem_Ico.mp atL.1).1
    apply keep lf (tail _ below) (tail _ (by omega))
    by_cases same : l.val = i
    · have eq : l = a := Fin.ext same
      subst l
      exact result
    · have prev : l.val < i := by omega
      have apart : (vec p).atIndex l.val+1 < (vec p).atIndex i := by
        simp [vec,DotProduct.View.atIndex]; omega
      have aIndex : (vec p).atIndex a.val = (vec p).atIndex i := rfl
      apply keep fr _ _ (h.written l prev)
      · simp [rowWrites,scratch,Finset.mem_Ico,aIndex,show ctl = 256 from rfl]; omega
      · simp [rowWrites,scratch,Finset.mem_Ico,aIndex,show ctl = 256 from rfl]; omega
  have entry : Cursor v p I 0 t :=
    ⟨stable 0 m t start (hf.mono iFrame),index,one,by simpa using left,by intro i hi; omega⟩
  obtain ⟨u,k,step,kb,keep',out,_⟩ := Control.scan (r := 175) room osc
    (fun i j m h eq => by
      have hj : j = n-i := Int.ofNat_inj.mp (eq.symm.trans h.sum)
      exact address_word (hj ▸ (Nat.sub_le n i).trans (by omega)))
    move rowStep n 0 t entry left
  change k ≤ 3+n*(B+5) at kb
  exact ⟨u,3+k,head.seq step,by omega,(hf.mono (iFrame.trans temp)).trans keep',
    by simpa using out.ctx,fun j => out.written j (by simpa using j.isLt)⟩

end LinftySVP.Layered.Main.Impl.Leaf.VectorScan
