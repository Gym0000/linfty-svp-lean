import LinftySVP.Layered.Impl.ExactSmall.Enumerate
import LinftySVP.Layered.Impl.ExactSmall.Readback

/-! Fixed scan and publication suffix for the exact-small part. The
stopping memory is a canonical packet on the caller's original window. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Kernel
open Algorithm Structured Kit Model
open ReduceBasis (addressWidth)

def prepare : Ops := [.add 70 77 74,.add 60 76 74,.add 71 69 74,.add 83 0 66]
def finish : Ops := [.add 86 69 69,.store 0 86,.add 86 0 86,.add 86 86 66,.store 1 86]
def code : Text := .seq Enumerate.code (.seq (block prepare) (.seq Readback.code (block finish)))
def emitSteps (n K : ℕ) := 4 + (11*n+40+30*K.size)*n+3+5

private theorem start {w : Window} {m : Memory} {n R p q : ℕ}
    (st : Search.Inputs m n R p) (key : m 77 = q) (base : m 0 = w.ptr)
    (dim : n ≤ w.hi) (hi : p ≤ w.hi) (pw : w.ptr ≤ w.hi) (qw : q.size ≤ (w.env 0).width) :
    let u := evalBlock prepare m
    Steps w (block prepare) m u 4 ∧ SameOutside {60,70,71,83} m u ∧ Score.Inputs u n R q ∧
      u 60 = (p : ℤ) ∧ u 71 = (n : ℤ) ∧ u 83 = (w.ptr+1 : ℕ) := by
  obtain ⟨rad,r,one,d,zero,ptr⟩ := st
  have wp : addressBits p ≤ (w.env 0).width := addressWidth hi
  have wb : addressBits w.ptr ≤ (w.env 0).width := addressWidth pw
  have wn : addressBits n ≤ (w.env 0).width := addressWidth dim
  have wq : addressBits q ≤ (w.env 0).width := qw
  have room := w.above
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w prepare m := by
    simp [prepare,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,d,zero,ptr,key,one,base,show bits 0 = 0 from rfl]; omega
  have touch : writesIn {60,70,71,83} prepare m := by simp [prepare,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩
  · constructor <;> simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rad,r,one,d,zero,key]
  · simp [prepare,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,d,zero,base,one]

private theorem publish {w : Window} {m : Memory} {n : ℕ} (xs : List ℤ) (len : xs.length = 2*n)
    (cells : Cells m (w.ptr+1) xs) (room : w.ptr+1+2*n ≤ w.hi)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi) (one : m 66 = 1) (dim : m 69 = n) :
    let u := evalBlock finish m
    Steps w (block finish) m u 5 ∧ SameOutside (footprint w) m u ∧ PacketData w xs u := by
  have above := w.above
  have wp : addressBits w.ptr ≤ (w.env 0).width := addressWidth (by omega)
  have wn : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have w257 : bits 257 ≤ (w.env 0).width := addressWidth (show 257 ≤ w.hi by omega)
  have pair : (n : ℤ)+n = (↑(2*n : ℕ) : ℤ) := by push_cast; ring
  have packetEnd : (w.ptr : ℤ)+(n+n) = (↑(w.ptr+2*n : ℕ) : ℤ) := by push_cast; ring
  have wp2 : bits ((n : ℤ)+n) ≤ (w.env 0).width := pair ▸ addressWidth (by omega)
  have wend : bits ((w.ptr : ℤ)+(n+n)) ≤ (w.env 0).width := packetEnd ▸ addressWidth (by omega)
  have wend' : bits ((w.ptr : ℤ)+(n+n)+1) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+(n+n)+1 = (↑(w.ptr+2*n+1 : ℕ) : ℤ) by push_cast; ring]
    exact addressWidth (by omega)
  have safe : safeBlock w finish m := by
    simp (disch := omega) [finish,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,ite_eq_right,memoryAddresses,operands,base,brk,dim,one]
    omega
  let ds : Finset ℕ := {86,w.ptr,257}
  have writes : writesIn ds finish m := by
    simp (disch := omega) [ds,finish,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,
      Finsupp.update_apply,ite_eq_right,base,brk,dim,one]
  have frame := evalBlock_frame writes
  have keep (i : ℕ) (a : i ∉ ds) := frame i a
  have small : ds ⊆ footprint w := by
    intro i hi; simp [ds] at hi; rcases hi with rfl|eq|rfl <;> simp [footprint, *] <;> omega
  refine ⟨Steps.block _ safe,frame.mono small,
    (keep 0 (by simp [ds]; omega)).trans base,(keep 1 (by simp [ds]; omega)).trans brk,
    (keep 2 (by simp [ds]; omega)).trans top,?_,by omega,?_,?_⟩
  · simp (disch := omega) [evalBlock,finish,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      ite_eq_right,base,brk,dim,one,len]
    ring
  · simp (disch := omega) [evalBlock,finish,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      ite_eq_right,base,brk,dim,one,len]
    ring
  · intro j hj
    exact (keep _ (by simp [ds]; omega)).trans (cells j hj)

/-- Once the scaled table is installed, no instructions need the LLL
workspace. The result covers the canonical words, packet registers, break,
same-run time, arbitrary placement, and all of the caller's other cells. -/
theorem run {w : Window} {m : Memory} {n p D K : ℕ} (A : C5.Mat n n)
    (H : Fin n → Fin n → ℤ) (table : Scaled A H D) (pos : 0 < n) (dp : 0 < D) (dk : D ≤ K)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi)
    (dim : m 69 = n) (one : m 66 = 1) (zero : m 74 = 0) (ptr : m 76 = p) (den : m 85 = D)
    (data : Cells m p (rowWords (List.ofFn H))) (apart : w.ptr+1+2*n ≤ p) (hi : p+n*n ≤ w.hi)
    (width : (C14.count n).size ≤ (w.env 0).width) (kw : K.size ≤ (w.env 0).width)
    (bounds : ∀ i, C14.radius n * mass (List.ofFn (H i)) ≤ K) :
    let c := (C14.scan A (C14.count n) le_rfl (C14.seed n)).out
    ∃ u k, Steps w code m u k ∧ k ≤ Enumerate.steps n + emitSteps n K ∧
      SameOutside (footprint w) m u ∧ PacketData w (wordsV (C14.sample A c).point) u := by
  let c := (C14.scan A (C14.count n) le_rfl (C14.seed n)).out
  let rows := List.ofFn H
  have len : rows.length = n := List.length_ofFn
  have above := w.above
  have lo : 256 < p := by omega
  have dimRoom : n ≤ w.hi := by omega
  obtain ⟨v,i,scan,ic,f0,st,win⟩ := Enumerate.run A H table pos dp dim one zero ptr data lo hi dimRoom width kw bounds
  obtain ⟨prep,f1,si,vptr,vc,vdest⟩ := start st win ((f0 0 (by decide)).trans base) dimRoom
    (by omega) (by omega) ((Nat.size_le_size c.isLt.le).trans width)
  let small : Finset ℕ := Enumerate.regs ∪ {60,70,71,83}
  have first : SameOutside small m (evalBlock prepare v) := (f0.mono Finset.subset_union_left).trans
    (f1.mono Finset.subset_union_right)
  have less {j : ℕ} (h : 256 < j) : j ∉ small := by simp [small,Enumerate.high h]; omega
  have bw : (2*C14.radius n+1).size ≤ (w.env 0).width := (Nat.size_le_size
    (Nat.le_self_pow pos.ne' (C14.radix n))).trans width
  obtain ⟨t,j,out,jc,fw,returned⟩ := Readback.run (q := c.val) rows si vptr vdest
    ((first 85 (by decide)).trans den) (by simpa only [len] using vc)
    (fun j hj => (first _ (less (by omega))).trans (data j hj)) (by omega) (by simpa only [len] using apart)
    (by simpa only [len] using hi) (by simpa only [len] using dimRoom) (C14.radius_pos _) dp dk
    ((Nat.size_le_size c.isLt.le).trans width) bw kw (fun f hf => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf; exact bounds i)
  rw [Readback.output_sample table dp] at returned
  have stable (j : ℕ) (h : j ∉ small) (h' : j ∉ Readback.regs) (hj : j ≤ 256) : t j = m j := by
    exact (fw _ (by simp [Readback.writes,h']; omega)).trans (first _ h)
  have vectorLen : (wordsV (C14.sample A c).point).length = 2*n := by
    simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
  obtain ⟨publication,fp,packet⟩ := publish _ vectorLen returned (by omega)
    ((stable 0 (by decide) (by decide) (by decide)).trans base)
    ((stable 1 (by decide) (by decide) (by decide)).trans brk)
    ((stable 2 (by decide) (by decide) (by decide)).trans top)
    ((stable 66 (by decide) (by decide) (by decide)).trans one)
    ((stable 69 (by decide) (by decide) (by decide)).trans dim)
  have incl : small ⊆ footprint w := by
    intro x hx; apply Finset.mem_union_left; apply Finset.mem_range.mpr
    by_contra h; exact less (by omega) hx
  have inclOut : Readback.writes (w.ptr+1) rows.length ⊆ footprint w := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · apply Finset.mem_union_left; apply Finset.mem_range.mpr
      by_contra h; exact Readback.high (by omega) hx
    · obtain ⟨l,r⟩ := Finset.mem_Ico.mp hx
      apply Finset.mem_union_right; apply Finset.mem_Ico.mpr; omega
  exact ⟨_,_,scan.seq (prep.seq (out.seq publication)),by
    unfold emitSteps; rw [len] at jc; omega,
    (first.mono incl).trans ((fw.mono inclOut).trans fp),packet⟩

end LinftySVP.Layered.Main.Impl.ExactSmall.Kernel
