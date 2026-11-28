import LinftySVP.Layered.Impl.Terminal.HeavyLayout
import LinftySVP.Layered.Impl.Terminal.Buckets

/-! The physical builder writes the zero-child count, both aligned links
and one dominance count. A zero digit skips the optional predecessor load. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Cell
open Algorithm Structured Kit Machine

def firstOps : Ops :=
  [.emod 168 165 162,.ediv 169 165 163,.mul 169 169 163,.add 169 169 168,
   .add 170 141 169,.load 170 170,.store 167 170,.mul 171 169 three,.add 171 157 171,
   .add 167 167 one,.store 167 171,.mul 172 162 three,.add 171 171 172,.add 167 167 one,
   .store 167 171,.add 167 167 one,.add 173 141 165,.load 170 173,.ediv 174 165 162,.emod 174 174 two]
def addOps : Ops := [.sub 173 173 162,.load 173 173,.add 170 170 173]
def lastOps : Ops := [.store 166 170,.add 166 166 one,.add 165 165 one]

open private Machine.layerCell from LinftySVP.Layered.Impl.Terminal.Buckets
theorem text_eq : Machine.layerCell = seqs [block firstOps,.ifPos 174 (block addOps) .skip,block lastOps] := rfl

structure Cursor (m : Memory) (src links stride i dst out : ℕ) : Prop where
  oldCounts : m 141 = src
  oldLinks : m 157 = links
  stepSize : m 162 = stride
  double : m 163 = ((2*stride : ℕ) : ℤ)
  index : m 165 = i
  countPtr : m 166 = dst
  linkPtr : m 167 = out
  one : m 241 = 1
  two : m 242 = 2
  three : m 243 = 3

structure Room (w : Window) (src links stride i dst out : ℕ) : Prop where
  countsHigh : 257 < src
  linksHigh : 257 < links
  positive : 0 < stride
  oldBefore : src+i < dst
  outputBefore : dst < out
  last : out+3 ≤ w.hi
  children : links+3*(firstIndex stride i+stride) ≤ w.hi

def value (i stride old prev : ℕ) := if 0 < i/stride%2 then old+prev else old
def regs : Finset ℕ := Finset.Ico 165 175 ∪ {ctl}
def writes (dst out : ℕ) := regs ∪ {dst,out,out+1,out+2}

private def headTrace (src links stride i out x child : ℕ) : List Merge.Words.Instruction :=
  let q := i/(2*stride)
  let f := firstIndex stride i
  let ptr := links+3*f
  [.mod 168 165 162 i stride,.div 169 165 163 i (2*stride),.mul 169 169 163 q (2*stride),
   .add 169 169 168 (q*(2*stride)) (i%stride),.add 170 141 169 src f,.load 170 170 (src+f) child,
   .store 167 170 out child,.mul 171 169 243 f 3,.add 171 157 171 links (3*f),
   .add 167 167 241 out 1,.store 167 171 (out+1) ptr,.mul 172 162 243 stride 3,
   .add 171 171 172 ptr (3*stride),.add 167 167 241 (out+1) 1,.store 167 171 (out+2) (ptr+3*stride),
   .add 167 167 241 (out+2) 1,.add 173 141 165 src i,.load 170 173 (src+i) x,
   .div 174 165 162 i stride,.mod 174 174 242 (i/stride) 2]

private def plusTrace (src i stride x prev : ℕ) : List Merge.Words.Instruction :=
  [.sub 173 173 162 (src+i) stride,.load 173 173 (src+(i-stride)) prev,.add 170 170 173 x prev]

private def endTrace (dst i x : ℕ) : List Merge.Words.Instruction :=
  [.store 166 170 dst x,.add 166 166 241 dst 1,.add 165 165 241 i 1]

local macro "cell_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Merge.Words.valid,Merge.Words.replay,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,
    regs,writes,show ctl = 256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | rfl | assumption) | skip))

private theorem first_le (s i : ℕ) : firstIndex s i ≤ i := by
  unfold firstIndex
  have parts := Nat.div_add_mod i (2*s)
  have modLe : i%s ≤ i%(2*s) := by
    by_cases hz : s=0
    · simp [hz]
    · have eqn := Nat.mod_mod_of_dvd i (show s ∣ 2*s from dvd_mul_left ..)
      rw [← eqn]; exact Nat.mod_le _ _
  rw [Nat.mul_comm (2*s)] at parts
  omega

structure Read (m : Memory) (src links stride i out x left : ℕ) : Prop where
  index : m 165 = i
  old : m 170 = x
  pointer : m 173 = ((src+i : ℕ) : ℤ)
  bit : m 174 = ((i/stride%2 : ℕ) : ℤ)
  next : m 167 = ((out+3 : ℕ) : ℤ)
  count : m out = left
  zeroChild : m (out+1) = ((links+3*firstIndex stride i : ℕ) : ℤ)
  oneChild : m (out+2) = ((links+3*(firstIndex stride i+stride) : ℕ) : ℤ)

theorem head_path {w : Window} {m : Memory} {src links stride i dst out x left : ℕ}
    (h : Cursor m src links stride i dst out) (fit : Room w src links stride i dst out)
    (root : m (src+firstIndex stride i) = left) (current : m (src+i) = x)
    (small : x ≤ w.hi ∧ left ≤ w.hi) :
    let u := evalBlock firstOps m
    Steps w (block firstOps) m u 20 ∧ SameOutside (regs ∪ {out,out+1,out+2}) m u ∧
      Read u src links stride i out x left ∧ u 166 = (dst : ℤ) := by
  obtain ⟨cs,ds,step,dbl,index,dest,link,one,two,three⟩ := h
  obtain ⟨high,above,pos,old,order,room,children⟩ := fit
  let f := firstIndex stride i
  have le : f ≤ i := first_le ..
  have q := Nat.div_le_self i (2*stride)
  have k := Nat.div_le_self i stride
  have base := Nat.div_mul_le_self i (2*stride)
  have modLe := Nat.mod_le i stride
  have fEq : i/(2*stride)*(2*stride)+i%stride = f := rfl
  have mul : f*3=3*f := Nat.mul_comm ..
  have smul : stride*3=3*stride := Nat.mul_comm ..
  have target : links+3*(f+stride) = links+3*f+3*stride := by ring
  change m (src+f) = left at root
  change links+3*(f+stride) ≤ _ at children
  rw [target] at children
  have ok : Merge.Words.valid w (regs ∪ {out,out+1,out+2}) (headTrace src links stride i out x left) m := by
    unfold headTrace
    cell_trace
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w firstOps m at safe
  change writesIn (regs ∪ {out,out+1,out+2}) firstOps m at touch
  change evalBlock firstOps m = Merge.Words.replay (headTrace src links stride i out x left) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;> rw [eqn]
  · constructor <;> unfold headTrace <;> cell_trace
  · unfold headTrace; cell_trace

private def conditional : Text := .ifPos 174 (block addOps) .skip
private def extra : Finset ℕ := {170,173,ctl}

private theorem add_path {w : Window} {m : Memory} {src stride i x prev : ℕ}
    (a : m 173 = ((src+i : ℕ) : ℤ)) (s : m 162 = stride) (old : m 170 = x)
    (bit : m 174 = ((i/stride%2 : ℕ) : ℤ)) (high : 256 < src) (room : src+i < w.hi)
    (bounds : x ≤ w.hi ∧ prev ≤ w.hi)
    (read : 0 < i/stride%2 → m (src+(i-stride)) = prev) :
    ∃ u k, Steps w conditional m u k ∧ k ≤ 4 ∧ SameOutside extra m u ∧ u 170 = (value i stride x prev : ℤ) := by
  have reg : ctl < w.hi := by change 256 < _; omega
  have small := Nat.mod_lt (i/stride) (by decide : 0 < 2)
  have width : bits (m 174) ≤ (w.env 0).width := bit ▸ Merge.Rank.address_word w (by omega)
  by_cases pos : 0 < i/stride%2
  · have le : stride ≤ i := by
      by_contra! bad
      rw [Nat.div_eq_of_lt bad] at pos; simp at pos
    have eff : src+i-stride = src+(i-stride) := by omega
    have cell := read pos
    have ok : Merge.Words.valid w extra (plusTrace src i stride x prev) m := by unfold extra plusTrace; cell_trace
    obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace reg ok
    change safeBlock w addOps m at safe
    change writesIn extra addOps m at touch
    change evalBlock addOps m = Merge.Words.replay (plusTrace src i stride x prev) m at eqn
    refine ⟨_,4,Steps.ifTrue (r := (174 : Fin 256)) (by change 0 < m 174; omega) reg width
      (Steps.block _ safe),le_rfl,evalBlock_frame touch,?_⟩
    rw [eqn,value,ite_eq_left pos]
    unfold plusTrace
    cell_trace
  · have off : ¬0 < m 174 := by rw [bit]; omega
    exact ⟨_,3,Steps.ifFalse (r := (174 : Fin 256)) off reg width (Steps.skip w m),by decide,
      (SameOutside.refl _ _).update (by simp [extra]) 1,by
        simpa [value,pos,Finsupp.update_apply,show ctl=256 by rfl] using old⟩

private theorem put_path {w : Window} {m : Memory} {dst i x : ℕ}
    (p : m 166 = dst) (idx : m 165 = i) (val : m 170 = x) (lit : m 241 = 1)
    (high : 256 < dst) (room : dst < w.hi) (ib : i ≤ w.hi) (xb : x ≤ w.hi) :
    let u := evalBlock lastOps m
    Steps w (block lastOps) m u 3 ∧ SameOutside ({165,166,dst} : Finset ℕ) m u ∧
      u dst = x ∧ u 165 = ((i+1 : ℕ) : ℤ) ∧ u 166 = ((dst+1 : ℕ) : ℤ) := by
  have ok : Merge.Words.valid w {165,166,dst} (endTrace dst i x) m := by unfold endTrace; cell_trace
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w lastOps m at safe
  change writesIn ({165,166,dst} : Finset ℕ) lastOps m at touch
  change evalBlock lastOps m = Merge.Words.replay (endTrace dst i x) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_,?_⟩ <;> rw [eqn] <;> unfold endTrace <;> cell_trace

structure Output (u : Memory) (links stride i dst out x prev left : ℕ) : Prop where
  newCount : u dst = (value i stride x prev : ℤ)
  first : u out = left
  child0 : u (out+1) = ((links+3*firstIndex stride i : ℕ) : ℤ)
  child1 : u (out+2) = ((links+3*(firstIndex stride i+stride) : ℕ) : ℤ)
  index : u 165 = ((i+1 : ℕ) : ℤ)
  countPtr : u 166 = ((dst+1 : ℕ) : ℤ)
  linkPtr : u 167 = ((out+3 : ℕ) : ℤ)

theorem path {w : Window} {m : Memory} {src links stride i dst out x prev left : ℕ}
    (h : Cursor m src links stride i dst out) (fit : Room w src links stride i dst out)
    (root : m (src+firstIndex stride i) = left) (current : m (src+i) = x)
    (previous : 0 < i/stride%2 → m (src+(i-stride)) = prev)
    (small : x ≤ w.hi ∧ left ≤ w.hi ∧ prev ≤ w.hi ∧ value i stride x prev ≤ w.hi) :
    ∃ u ticks, Steps w Machine.layerCell m u ticks ∧ ticks ≤ 27 ∧
      SameOutside (writes dst out) m u ∧ Output u links stride i dst out x prev left := by
  obtain ⟨start,f,ready,atDest⟩ := head_path h fit root current ⟨small.1,small.2.1⟩
  let v := evalBlock firstOps m
  obtain ⟨high,above,pos,old,order,room,children⟩ := fit
  have pre (j : ℕ) (lo : 256 < j) (hi : j < out) : v j = m j := f _ (by
    simp [regs,show ctl=256 by rfl]; omega)
  have regKeep {p : ℕ} (ne : p ∉ regs) (lo : p ≤ 256) : v p = m p := f _ (by simp [ne]; omega)
  obtain ⟨z,k,branch,cost,ef,answer⟩ := add_path (w := w) ready.pointer
    ((regKeep (p := 162) (by decide) (by decide)).trans h.stepSize) ready.old ready.bit (by omega) (by omega)
    ⟨small.1,small.2.2.1⟩ (fun yes => (pre _ (by omega) (by omega)).trans (previous yes))
  have dest : z 166 = dst := (ef _ (by decide)).trans atDest
  have one : z 241 = 1 := (ef _ (by decide)).trans ((regKeep (by decide) (by decide)).trans h.one)
  obtain ⟨finish,last,result,idx,dp⟩ := put_path dest ((ef _ (by decide)).trans ready.index) answer one
    (by omega) (by omega) (by omega) small.2.2.2
  let u := evalBlock lastOps z
  have after (j : ℕ) (lo : 256 < j) (nd : j ≠ dst) : u j = v j :=
    (last _ (by simp [nd]; omega)).trans (ef _ (by simp [extra,show ctl=256 by rfl]; omega))
  have before : regs ∪ {out,out+1,out+2} ⊆ writes dst out :=
    Finset.union_subset_union_right (Finset.subset_insert ..)
  have inside : extra ⊆ regs := by decide
  have final : ({165,166,dst} : Finset ℕ) ⊆ writes dst out := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_right _ (by simp)
  rw [text_eq]
  exact ⟨u,20+(k+(3+0)),start.seq (branch.seq (finish.seq (Steps.skip w u))),by omega,
    ((f.mono before).trans (ef.mono (inside.trans Finset.subset_union_left))).trans (last.mono final),
    ⟨result,(after _ (by omega) (by omega)).trans ready.count,(after _ (by omega) (by omega)).trans ready.zeroChild,
      (after _ (by omega) (by omega)).trans ready.oneChild,idx,dp,
      (last 167 (by simp; omega)).trans ((ef 167 (by decide)).trans ready.next)⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Cell
