import LinftySVP.Layered.Impl.Parameters.InverseBounds
import LinftySVP.Layered.Impl.ExactSmall.Clear

/-! The original matrix remains at ptr+2. Six words above its end separate it
from the determinant buffers. Save the window top in the first of these words
for restoration after the inverse-table computation. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.InverseInput
open Algorithm Structured Model Kit Prime.Prepare Leaf ReduceBasis
open private start_run from LinftySVP.Layered.Impl.ExactSmall.Clear

def spill (w : Window) (n : ℕ) := w.ptr+2+2*(n*n)
def output (w : Window) (n : ℕ) := spill w n+6+3*(n*n)

def workspace (w : Window) (n : ℕ) (space : output w n+2*(n*n) ≤ w.hi) :
    InversePass.Workspace w n :=
  ⟨w.ptr+2,spill w n,output w n,by have := w.above; omega,le_rfl,le_rfl,space⟩

theorem rootSpace (a : Input) : output (rootWindow a) a.n+2*(a.n*a.n) ≤ (rootWindow a).hi := by
  have h := packet_capacity a.n a.S
  unfold packetPadding at h
  change 258+2+2*(a.n*a.n)+6+3*(a.n*a.n)+2*(a.n*a.n) ≤ cap a.n a.S
  unfold cap
  rw [Nat.add_mul]
  omega

private def regs : Ops :=
  [.const 5 0,.const 4 2,.add 27 69 5,.add 110 0 4,.add 25 76 5,.store 25 2,.add 66 85 5]

def code : Text := .seq (block ExactSmall.Clear.start) (.seq ExactSmall.Clear.denominators (block regs))

def changes (w : Window) (n : ℕ) : Finset ℕ := Finset.Icc 3 256 ∪ {spill w n}

structure Ready (a : Input) (w : Window) (m : Memory) : Prop where
  dim : m 27 = a.n
  source : m 110 = (w.ptr+2 : ℕ)
  scratch : m 25 = spill w a.n
  product : m 66 = denominator a.B
  saved : m (spill w a.n) = w.hi
  original : readWordsAt m (w.ptr+2) (pairs (entries a.B))

private theorem regs_path (a : Input) {w : Window} {m : Memory}
    (dim : m 69 = a.n) (base : m 0 = w.ptr) (top : m 2 = w.hi)
    (ptr : m 76 = spill w a.n) (den : m 85 = denominator a.B)
    (room : spill w a.n < w.hi) (word : bits (denominator a.B : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock regs m
    Steps w (block regs) m u 7 ∧ SameOutside (changes w a.n) m u ∧
      u 27 = a.n ∧ u 110 = (w.ptr+2 : ℕ) ∧ u 25 = spill w a.n ∧
      u 66 = denominator a.B ∧ u (spill w a.n) = w.hi := by
  have low := w.above
  have wide (x : ℕ) (hx : x ≤ w.hi) : addressBits x ≤ (w.env 0).width := addressWidth hx
  have wpos : 257 < spill w a.n := by unfold spill; omega
  have nn := Nat.le_mul_self a.n
  have ns : a.n ≤ w.hi := by unfold spill at room; omega
  have wn := wide _ ns
  have wp := wide _ (show w.ptr ≤ w.hi by unfold spill at room; omega)
  have wt := wide _ le_rfl
  have ws := wide _ room.le
  have wd : addressBits (denominator a.B) ≤ (w.env 0).width := word
  have two : bits 2 ≤ (w.env 0).width := wide 2 (by omega)
  have wz : bits 0 = 0 := rfl
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_⟩
  · simp (disch := omega) [regs,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,ite_eq_right,operands,memoryAddresses,dim,base,top,ptr,den,wz]; omega
  · simp [regs,writesIn,changes,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,ptr]
  · simp (disch := omega) [regs,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,base,top,ptr,den]
    omega

theorem path (a : Input) {w : Window} {m : Memory} (data : PacketData w (wordsB a.B) m)
    (fit : stdWidth a ≤ w.width) (room : spill w a.n < w.hi) :
    ∃ u, Steps w code m u (8+(8*(a.n*a.n)+3+7)) ∧ SameOutside (changes w a.n) m u ∧ Ready a w u := by
  let xs := entries a.B
  have len : xs.length = a.n*a.n := entries_length _
  have asWords : wordsB a.B = (a.n : ℤ)::pairs xs := ExactSmall.Clear.matrixWords _
  have orig : readWordsAt m (w.ptr+2) (pairs xs) := by
    have all : readWordsAt m (w.ptr+1) ((a.n : ℤ)::pairs xs) := asWords ▸ data.word
    exact all.cons.2
  have size := Prime.Prepare.integer_widths (a := a) fit
  have d : ExactSmall.common xs = denominator a.B := by
    simp [ExactSmall.common,xs,entries,denominator,List.map_flatten,List.map_ofFn,List.prod_flatten,
      List.prod_ofFn,Function.comp_def]
  obtain ⟨start,f0,one,dim,_,dest,acc,ptr,left⟩ := start_run a.B data
  have low := w.above
  obtain ⟨v,scan,f1,prod⟩ := ExactSmall.Clear.denominators_run (w := w) xs (w.ptr+2) 1 ptr acc
    (by simpa only [len] using left) one (orig.keep f0 (by omega) (by decide)) (by omega)
    (by (rw [len]; exact room.le)) (by decide) (by rw [Nat.one_mul,d]; exact size.1)
  rw [Nat.one_mul,d] at prod
  rw [len] at scan
  have vdim := (f1 69 (by decide)).trans dim
  have vdest : v 76 = spill w a.n := (f1 76 (by decide)).trans dest
  have vbase := (f1 0 (by decide)).trans ((f0 0 (by decide)).trans data.base)
  have vtop := (f1 2 (by decide)).trans ((f0 2 (by decide)).trans data.top)
  obtain ⟨last,fr,hd,hs,hp,hD,ht⟩ := regs_path a vdim vbase vtop vdest prod room size.1
  have small : SameOutside (Finset.Icc 3 256) m v :=
    (f0.mono (by decide)).trans (f1.mono (by decide))
  have frame := (small.mono (Finset.subset_union_left (s₂ := {spill w a.n}))).trans fr
  refine ⟨_,start.seq (scan.seq last),frame,hd,hs,hp,hD,ht,?_⟩
  intro i hi
  have sz : (pairs xs).length = 2*(a.n*a.n) := (pairs_length _).trans (congrArg (2*·) len)
  have ii : i < 2*(a.n*a.n) := (show i < (pairs xs).length from hi).trans_le sz.le
  exact (frame _ (by (simp [changes,spill]; omega))).trans (orig i hi)

end LinftySVP.Layered.Main.Impl.Parameters.InverseInput
