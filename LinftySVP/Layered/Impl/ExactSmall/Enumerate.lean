import LinftySVP.Layered.Impl.ExactSmall.Counters
import LinftySVP.Layered.Impl.ExactSmall.Search

/-! Seed the incumbent from the first LLL column, then run the whole
descending scan. No candidate table is allocated. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Enumerate
open Algorithm Structured Kit
open ReduceBasis (addressWidth)

def prepare : Ops := [.add 70 77 74,.add 60 76 74,.add 71 69 74,.const 72 0]
def cache : Ops := [.add 78 72 74]
def code : Text := .seq Counters.code (.seq (block prepare) (.seq Score.code (.seq (block cache) Search.code)))
def regs : Finset ℕ := Counters.writes ∪ Search.writes
def setupSteps (n : ℕ) := 10*n+20+4+((11*n+18)*n+3)+1
def probeSteps (n : ℕ) := (11*n+18)*n+16
def steps (n : ℕ) := setupSteps n + probeSteps n * C14.count n + 3

theorem high {i : ℕ} (h : 256 < i) : i ∉ regs := by
  simp [regs,Counters.writes,Search.upperCells h,show ctl = 256 from rfl]; omega

private theorem start {w : Window} {m : Memory} {n R p q : ℕ}
    (regsIn : Search.Inputs m n R p) (seed : m 77 = q) (qw : q.size ≤ (w.env 0).width)
    (lo : 256 < p) (hi : p ≤ w.hi) (dim : n ≤ w.hi) :
    let v := evalBlock prepare m
    Steps w (block prepare) m v 4 ∧ SameOutside {60,70,71,72} m v ∧
      Score.Inputs v n R q ∧ v 60 = (p : ℤ) ∧ v 71 = (n : ℤ) ∧ v 72 = 0 := by
  obtain ⟨br,rr,one,d,z,ptr⟩ := regsIn
  have wq : addressBits q ≤ (w.env 0).width := qw
  have wp : addressBits p ≤ (w.env 0).width := addressWidth hi
  have wn : addressBits n ≤ (w.env 0).width := addressWidth dim
  have safe : safeBlock w prepare m := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,ptr,d,z,seed,show bits 0 = 0 from rfl]; omega
  have touch : writesIn {60,70,71,72} prepare m := by simp [prepare,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩
  · constructor <;> simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,br,rr,one,d,z,seed]
  · simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,d,z]

/-- For every positive common denominator and every represented integral
matrix, register 77 contains precisely the code selected by C14.scan. -/
theorem run {w : Window} {m : Memory} {n p D K : ℕ} (A : C5.Mat n n)
    (H : Fin n → Fin n → ℤ) (table : Scaled A H D) (positive : 0 < n) (dp : 0 < D)
    (dim : m 69 = n) (one : m 66 = 1) (zero : m 74 = 0) (ptr : m 76 = p)
    (data : Cells m p (rowWords (List.ofFn H))) (lo : 256 < p) (hi : p+n*n ≤ w.hi) (dimRoom : n ≤ w.hi)
    (width : (C14.count n).size ≤ (w.env 0).width) (kw : K.size ≤ (w.env 0).width)
    (bounds : ∀ i, C14.radius n * mass (List.ofFn (H i)) ≤ K) :
    ∃ u k, Steps w code m u k ∧ k ≤ steps n ∧ SameOutside regs m u ∧
      Search.Inputs u n (C14.radius n) p ∧
      u 77 = ((C14.scan A (C14.count n) le_rfl (C14.seed n)).out.val : ℤ) := by
  let rows := List.ofFn H
  let R := C14.radius n
  let M := C14.count n
  let seed := C14.seed n
  have sw : seed.val.size ≤ (w.env 0).width := (Nat.size_le_size seed.isLt.le).trans width
  have bw : (2*R+1).size ≤ (w.env 0).width := (Nat.size_le_size
    (Nat.le_self_pow positive.ne' (C14.radix n))).trans width
  have length : rows.length = n := List.length_ofFn
  have bound (f) (hf : f ∈ rows) : R * mass (List.ofFn f) ≤ K := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf; exact bounds i
  obtain ⟨v,countPath,f0,rad,base,howMany,seedCode⟩ := Counters.run n dim zero one positive (by omega) width
  have init : Search.Inputs v n R p := ⟨base,rad,(f0 66 (by decide)).trans one,
    (f0 69 (by decide)).trans dim,(f0 74 (by decide)).trans zero,(f0 76 (by decide)).trans ptr⟩
  obtain ⟨prep,f1,s1,p1,n1,z1⟩ := start init seedCode sw lo (by omega) dimRoom
  have first := f0.mono (show Counters.writes ⊆ regs by decide)
  have pre := first.trans (f1.mono (show {60,70,71,72} ⊆ regs by decide))
  have data' : Cells (evalBlock prepare v) p (rowWords rows) := fun j hj => (pre _ (high (by omega))).trans (data j hj)
  obtain ⟨t,i,seedRun,ic,f2,_,scoreVal⟩ := Score.run (a := 0) rows s1 p1 (by simpa only [length] using n1)
    z1 data' lo (by simpa only [length] using hi) (by simpa only [length] using dimRoom)
    (C14.radius_pos _) sw bw kw bound (Nat.zero_le _)
  simp only [length,Nat.zero_max] at ic scoreVal
  have firstPart := pre.trans (f2.mono (show Score.writes ⊆ regs by decide))
  have z := (firstPart 74 (by decide)).trans zero
  have scoreWidth : addressBits (score R seed.val rows) ≤ (w.env 0).width := (Nat.size_le_size (score_bound rows bound)).trans kw
  have safe : safeBlock w cache t := by
    change t 72 = (score R seed.val rows : ℤ) at scoreVal
    simp [cache,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,
      scoreVal,z,show bits 0 = 0 from rfl]; omega
  have touch : writesIn {78} cache t := by simp [cache,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let y := evalBlock cache t
  have f3 : SameOutside {78} t y := evalBlock_frame touch
  have before := firstPart.trans (f3.mono (show {78} ⊆ regs by decide))
  have fromV : SameOutside Search.writes v y := (f1.mono (by decide)).trans
    ((f2.mono (by decide)).trans (f3.mono (by decide)))
  have kept (j : ℕ) (a : j ∉ ({60,70,71,72} : Finset ℕ)) (b : j ∉ Score.writes) (c : j ∉ ({78} : Finset ℕ)) :
      y j = v j := (f3 j c).trans ((f2 j b).trans (f1 j a))
  have cached : y 78 = (score R seed.val rows : ℤ) := by
    simp [y,cache,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,scoreVal,z,rows,seed,R]
  obtain ⟨u,j,loop,jc,f4,win,_⟩ := Search.run rows length (init.keep fromV)
    ((kept 75 (by decide) (by decide) (by decide)).trans howMany)
    ((kept 77 (by decide) (by decide) (by decide)).trans seedCode) cached
    (fun j hj => (before _ (high (by omega))).trans (data j hj)) lo hi dimRoom (C14.radius_pos _)
    width bw kw bound
  refine ⟨u,_,countPath.seq (prep.seq (seedRun.seq ((Steps.block _ safe).seq loop))),?_,
    before.trans (f4.mono (by decide)),(init.keep fromV).keep f4,?_⟩
  · change 10*n+20+(4+(i+(1+j))) ≤ _
    dsimp only [steps,setupSteps,probeSteps]
    omega
  · exact win.trans (congrArg Nat.cast (winner_scanFrom table dp M le_rfl (pure seed)))

end LinftySVP.Layered.Main.Impl.ExactSmall.Enumerate
