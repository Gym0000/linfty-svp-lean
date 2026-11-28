import LinftySVP.Layered.Impl.Terminal.Retrieval
import LinftySVP.Layered.Impl.Merge.Words

/-! Physical descent in the binary group directory. Each internal record
contains a zero-child count and two suffix-specific links. No query copies
the list of IDs or scans the skipped subtree. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit Merge

def probe : Ops := [.load 110 107,.sub 111 110 108]
def leftOps : Ops := [.add 112 107 104,.load 107 112,.sub 103 103 104]
def rightOps : Ops := [.sub 108 108 110,.add 112 107 106,.load 107 112,.sub 103 103 104]
def body : Text := .seq (block probe) (.ifPos 111 (block leftOps) (block rightOps))
def readId : Ops := [.load 110 107,.add 110 110 108,.load 109 110]
def code : Text := .seq (.whilePos 103 body) (block readId)
def scratch : Finset ℕ := {103,107,108,109,110,111,112,ctl}

structure Cursor (m : Memory) (d p k : ℕ) : Prop where
  depth : m 103 = d
  one : m 104 = 1
  two : m 106 = 2
  ptr : m 107 = p
  rank : m 108 = k

def nextPtr (k c left right : ℕ) := if k < c then left else right
def nextRank (k c : ℕ) := if k < c then k else k-c

structure Branch (w : Window) (src : Memory) (p first left right : ℕ) : Prop where
  above : 256 < p
  space : p+2 < w.hi
  count : src p = (first : ℤ)
  zero : src (p+1) = (left : ℤ)
  one : src (p+2) = (right : ℤ)
  small : first ≤ w.hi
  leftBound : left ≤ w.hi
  rightBound : right ≤ w.hi

theorem high {i : ℕ} (hi : 256 < i) : i ∉ scratch := by
  simp [scratch,show ctl = 256 by rfl]; omega

private def leftTrace (d p child : ℕ) : List Words.Instruction :=
  [.add 112 107 104 p 1,.load 107 112 (p+1) child,.sub 103 103 104 (d+1) 1]
private def rightTrace (d p k first child : ℕ) : List Words.Instruction :=
  [.sub 108 108 110 k first,.add 112 107 106 p 2,.load 107 112 (p+2) child,.sub 103 103 104 (d+1) 1]


local macro "heavy_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,
    scratch,show ctl = 256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

open private difference_word from LinftySVP.Layered.Impl.Merge.Rank

private theorem probe_path {w : Window} {m : Memory} {p k first : ℕ}
    (pReg : m 107 = p) (kReg : m 108 = k) (load : m p = (first : ℤ))
    (lo : 256 < p) (room : p < w.hi) (kr : k ≤ w.hi) (cr : first ≤ w.hi) :
    let u := evalBlock probe m
    Steps w (block probe) m u 2 ∧ SameOutside ({110,111} : Finset ℕ) m u ∧
      u 110 = first ∧ u 111 = (first : ℤ)-k := by
  have pw : addressBits p ≤ (w.env 0).width := Rank.address_word w room.le
  have kw : addressBits k ≤ (w.env 0).width := Rank.address_word w kr
  have cw : addressBits first ≤ (w.env 0).width := Rank.address_word w cr
  have safe : safeBlock w probe m := by
    simp [probe,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,operands,memoryAddresses,pReg,kReg,load,pw,kw,cw]
    omega
  have touched : writesIn ({110,111} : Finset ℕ) probe m := by
    simp [probe,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_⟩ <;>
    simp [probe,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pReg,kReg,load]

theorem body_path {w : Window} {src m : Memory} {d p k first left right : ℕ}
    (h : Cursor m (d+1) p k) (b : Branch w src p first left right) (same : SameOutside scratch src m)
    (kr : k ≤ w.hi) (dr : d+1 ≤ w.hi) :
    ∃ t ticks, Steps w body m t ticks ∧ ticks ≤ 9 ∧ SameOutside scratch m t ∧
      Cursor t d (nextPtr k first left right) (nextRank k first) := by
  obtain ⟨lo,room,atCount,atLeft,atRight,cr,lcap,rcap⟩ := b
  let u := evalBlock probe m
  obtain ⟨test,f,cnt,flag⟩ := probe_path h.ptr h.rank ((same p (high lo)).trans atCount) lo (by omega) kr cr
  change u 111 = (first : ℤ)-k at flag
  change u 110 = (first : ℤ) at cnt
  have frame : SameOutside scratch m u := f.mono (by decide)
  have cur : Cursor u (d+1) p k :=
    ⟨(f 103 (by decide)).trans h.depth,(f 104 (by decide)).trans h.one,
     (f 106 (by decide)).trans h.two,(f 107 (by decide)).trans h.ptr,(f 108 (by decide)).trans h.rank⟩
  have s0 := ((same.trans frame) _ (high (i := p+1) (by omega))).trans atLeft
  have s1 := ((same.trans frame) _ (high (i := p+2) (by omega))).trans atRight
  have ctlHi : ctl < w.hi := by change 256 < w.hi; omega
  have fw : bits (u 111) ≤ (w.env 0).width := flag ▸ difference_word w cr kr
  obtain ⟨depth,one,two,ptr,rank⟩ := cur
  by_cases on : k < first
  · have good : Words.valid w scratch (leftTrace d p left) u := by unfold leftTrace; heavy_words
    obtain ⟨safe,touch,eqn⟩ := Words.trace ctlHi good
    change safeBlock w leftOps u at safe
    change writesIn scratch leftOps u at touch
    change evalBlock leftOps u = Words.replay (leftTrace d p left) u at eqn
    have yes := Steps.ifTrue (r := (111 : Fin 256)) (b := block rightOps)
      (by change 0 < u 111; omega) ctlHi fw (Steps.block _ safe)
    refine ⟨_,6,test.seq yes,by decide,frame.trans (evalBlock_frame touch),?_⟩
    constructor <;> rw [eqn] <;> unfold leftTrace <;> simp (config := {failIfUnchanged := false}) only [nextPtr,nextRank,ite_eq_left on] <;> heavy_words
  · have good : Words.valid w scratch (rightTrace d p k first right) u := by unfold rightTrace; heavy_words
    obtain ⟨safe,touch,eqn⟩ := Words.trace ctlHi good
    change safeBlock w rightOps u at safe
    change writesIn scratch rightOps u at touch
    change evalBlock rightOps u = Words.replay (rightTrace d p k first right) u at eqn
    have no := Steps.ifFalse (r := (111 : Fin 256)) (a := block leftOps)
      (by change ¬0 < u 111; omega) ctlHi fw (Steps.block _ safe)
    refine ⟨_,9,test.seq no,by decide,(frame.trans (evalBlock_frame touch)).update (by simp [scratch]) 1,?_⟩
    constructor <;> rw [eqn] <;> unfold rightTrace <;> simp (config := {failIfUnchanged := false}) only [nextPtr,nextRank,ite_eq_right on] <;> heavy_words

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
