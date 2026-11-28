import LinftySVP.Layered.Impl.Terminal.RadixScatter

/-! Both passes of the actual two-word LSD round, including the buffer swap.
The zero bucket and the one bucket are consecutive slices of one destination. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
open Algorithm Structured Kit Termination Search.Terminal
open private Machine.sortPass from LinftySVP.Layered.Impl.Terminal.Index

def countHead : Ops := [Machine.mov 152 148,Machine.mov 153 150,.const 154 0]
def scatterHead : Ops := [Machine.mov 152 148,Machine.mov 153 150,Machine.mov 157 149,
  .mul 158 154 Machine.two,.add 158 149 158]
def swapOps : Ops := [Machine.mov 152 148,Machine.mov 148 149,Machine.mov 149 152,.mul 151 151 Machine.two,.sub 153 160 151]
def roundRegs : Finset ℕ := {148,149,151,152,153,154,155,156,157,158,159,ctl}
def roundWrites (dst n : ℕ) := roundRegs ∪ Finset.Ico dst (dst+2*n)

structure Bank (src dst n p D : ℕ) (m : Memory) : Prop where
  source : m 148=src
  target : m 149=dst
  total : m 150=n
  divisor : m 151=D
  stop : m 160=((p+1 : ℕ) : ℤ)
  zero : m 240=0
  one : m 241=1
  two : m 242=2

def Separate (src dst n : ℕ) := src+2*n ≤ dst ∨ dst+2*n ≤ src

private theorem bank_after {s d n p D m u} {regs : Finset ℕ} (initial : Bank s d n p D m)
    (f : SameOutside regs m u) (ne : Disjoint ({148,149,150,151,160,240,241,242}:Finset ℕ) regs) : Bank s d n p D u := by
  have keep (i : ℕ) (h : i ∈ ({148,149,150,151,160,240,241,242}:Finset ℕ)) := f i (Finset.disjoint_left.mp ne h)
  exact ⟨(keep _ (by decide)).trans initial.source,(keep _ (by decide)).trans initial.target,(keep _ (by decide)).trans initial.total,
    (keep _ (by decide)).trans initial.divisor,(keep _ (by decide)).trans initial.stop,(keep _ (by decide)).trans initial.zero,
    (keep _ (by decide)).trans initial.one,(keep _ (by decide)).trans initial.two⟩

theorem sort_pass (xs : List Radix.Record) {src dst p D : ℕ} {m : Memory} (bank : Bank src dst xs.length p D m)
    (ls : 257<src) (ld : 257<dst) (sep : Separate src dst xs.length) (stored : Pairs m src xs) :
    ∃ u k, RawPath Machine.sortPass m u k ∧ k ≤ 29*xs.length+19 ∧ SameOutside (roundWrites dst xs.length) m u ∧
      Bank dst src xs.length p (D*2) u ∧ u 153=(p+1 : ℕ)-(↑(D*2 : ℕ) : ℤ) ∧ Pairs u dst (Radix.pass D xs) := by
  let a := evalBlock countHead m
  have first := raw_block countHead m (by decide)
  have f := block_frame (D := {152,153,154}) countHead m (by decide)
  have ba := bank_after bank f (by decide)
  have start : a 152=(src : ℤ) ∧ a 153=(xs.length : ℤ) ∧ a 154=0 := by
    simp [a,countHead,Machine.mov,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,bank.source,bank.total,bank.zero]
  have fresh := stored.keep (fun i hi _ => f _ (by simp; omega))
  obtain ⟨b,k₁,count,b₁,g,out⟩ := count_loop xs D a src 0 ls fresh start.1 start.2.2 ba.divisor ba.one ba.two start.2.1
  have bb := bank_after ba g (by decide)
  let zeros := (Radix.bucket (D : ℤ) false xs).length
  let split := dst+2*zeros
  have z : b 154=(zeros : ℤ) := by simpa [zeros] using out
  let c := evalBlock scatterHead b
  have head := raw_block scatterHead b (by decide)
  have h := block_frame (D := {152,153,157,158}) scatterHead b (by decide)
  have bc := bank_after bb h (by decide)
  have ptrs : c 152=(src : ℤ) ∧ c 153=(xs.length : ℤ) ∧ c 157=(dst : ℤ) ∧ c 158=(split : ℤ) := by
    simp [c,scatterHead,Machine.mov,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,
      bb.source,bb.target,bb.total,bb.zero,bb.two,z,split,mul_comm]
  have pre := (f.union_trans g).union_trans h
  have limit : split+2*(Radix.bucket (D : ℤ) true xs).length=dst+2*xs.length := by
    have := Radix.buckets_length (D : ℤ) xs; dsimp [split,zeros]; omega
  have fresh' : Pairs c src xs := stored.keep (fun i hi _ => pre _ (by simp [countWrites,countRegs,show ctl=256 by rfl]; omega))
  obtain ⟨v,k₂,scatter,b₂,fr,zeroBlock,oneBlock⟩ := scatter_loop xs D c src dst split ls ld le_rfl
    (by change src+2*xs.length ≤ dst ∨ split+2*(Radix.bucket (D : ℤ) true xs).length ≤ src; rwa [limit])
    fresh' ptrs.1 ptrs.2.2.1 ptrs.2.2.2 bc.divisor bc.one bc.two ptrs.2.1
  have heapEnd : bucketEnd split (D : ℤ) true xs=dst+2*xs.length := limit
  have splitLo : dst ≤ split := Nat.le_add_right ..
  have before := pre.union_trans fr
  have frame (i : ℕ) (small : i ≤ 256) (clean : i ∉ scatterBank) := fr i (by
    simp only [scatterWrites,Finset.mem_union,Finset.mem_Ico,not_or]; exact ⟨clean,by omega,by omega⟩)
  have bv : Bank src dst xs.length p D v := ⟨(frame _ (by decide) (by decide)).trans bc.source,
    (frame _ (by decide) (by decide)).trans bc.target,(frame _ (by decide) (by decide)).trans bc.total,
    (frame _ (by decide) (by decide)).trans bc.divisor,(frame _ (by decide) (by decide)).trans bc.stop,
    (frame _ (by decide) (by decide)).trans bc.zero,(frame _ (by decide) (by decide)).trans bc.one,
    (frame _ (by decide) (by decide)).trans bc.two⟩
  let u := evalBlock swapOps v
  have last := raw_block swapOps v (by decide)
  have lf := block_frame (D := {148,149,151,152,153}) swapOps v (by decide)
  have sum : Pairs v dst (Radix.pass D xs) := zeroBlock.append oneBlock
  have full := first.seq (count.seq (head.seq (scatter.seq (last.seq (.skip u)))))
  refine ⟨u,_,full,by change 3+(k₁+(5+(k₂+(5+0)))) ≤ _; omega,(before.union_trans lf).mono ?_,?_,?_,
    sum.keep (fun i lo _ => lf i (by simp; omega))⟩
  · intro i hi
    simp only [roundWrites,Finset.mem_union] 
    by_cases hr : i ∈ roundRegs
    · exact .inl hr
    have n₁ : i ∉ ({152,153,154}:Finset ℕ) := fun e => hr ((by decide : _ ⊆ roundRegs) e)
    have n₂ : i ∉ countWrites := fun e => hr ((by decide : countWrites ⊆ roundRegs) e)
    have n₃ : i ∉ ({152,153,157,158}:Finset ℕ) := fun e => hr ((by decide : _ ⊆ roundRegs) e)
    have n₄ : i ∉ scatterBank := fun e => hr ((by decide : scatterBank ⊆ roundRegs) e)
    have n₅ : i ∉ ({148,149,151,152,153}:Finset ℕ) := fun e => hr ((by decide : _ ⊆ roundRegs) e)
    change i ∈ ((({152,153,154} ∪ countWrites) ∪ {152,153,157,158}) ∪ scatterWrites D dst split xs) ∪ {148,149,151,152,153} at hi
    simp only [scatterWrites,Finset.mem_union,n₁,n₂,n₃,n₄,n₅,false_or,or_false,Finset.mem_Ico,heapEnd] at hi
    have cap : bucketEnd dst (D : ℤ) false xs=split := rfl
    right; apply Finset.mem_Ico.mpr; omega
  · constructor <;> simp [u,swapOps,Machine.mov,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,
      bv.source,bv.target,bv.divisor,bv.zero,bv.two,bv.one,bv.stop,bv.total]
  · simp [u,swapOps,Machine.mov,evalBlock,Named.Op.lower,Main.bank,Op.eval,Finsupp.update_apply,bv.divisor,bv.two,bv.stop]

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
