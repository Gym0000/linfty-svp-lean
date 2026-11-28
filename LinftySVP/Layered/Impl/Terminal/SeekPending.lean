import LinftySVP.Layered.Impl.Terminal.SlotPrices
import LinftySVP.Layered.Impl.Terminal.Next

/-! A successful seek publishes original row addresses from the two real
occurrence IDs and schedules the report guard. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
open private Machine.pending from LinftySVP.Layered.Impl.Terminal.Next

def rowLoads : List Load := [(160,12),(161,13),(162,2)]
def rowMath : Ops := [.mul 163 154 162,.add 160 160 163,.mul 163 155 162,.add 161 161 163]
def pairs : List Save := [(5,160),(6,161),(4,Machine.two)]
def pendingFlags : Ops := [.const 178 0,.const 4 1,.const 25 0]
def pendingRegs : Finset ℕ := {160,161,162,163,178,245,4,25}
def pendingWrites (s : ℕ) := pendingRegs ∪ {s+4,s+5,s+6}

structure Addresses (s left right : ℕ) (m : Memory) : Prop where
  lhs : m (s+5)=left
  rhs : m (s+6)=right
  phase : m (s+4)=2
  exitSeek : m 178=0
  active : m 4=1
  status : m 25=0

theorem pending_path {w : Window} {m : Memory} {s left right stride i j : ℕ}
    (sp : m 244=s) (two : m 242=2) (lp : m (s+12)=left) (rp : m (s+13)=right) (width : m (s+2)=stride)
    (li : m 154=i) (ri : m 155=j) (low : 257<s) (room : s+13 < w.hi) (ipos : i≤w.hi) (jpos : j≤w.hi)
    (str : stride≤w.hi) (lfit : left+i*stride≤w.hi) (rfit : right+j*stride≤w.hi) :
    ∃ u, Steps w Machine.pending m u 25 ∧ SameOutside (pendingWrites s) m u ∧ Addresses s (left+i*stride) (right+j*stride) u := by
  have checked : ∀ t ∈ rowLoads, t.1.val≠244 ∧ s+t.2<w.hi ∧ bits (m (s+t.2)) ≤ (w.env 0).width := by
    intro t ht; simp only [rowLoads,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> dsimp
    · exact ⟨by decide,by omega,lp ▸ Merge.Rank.address_word w (by omega)⟩
    · exact ⟨by decide,by omega,rp ▸ Merge.Rank.address_word w (by omega)⟩
    · exact ⟨by decide,by omega,width ▸ Merge.Rank.address_word w str⟩
  have valid : ∀ t ∈ rowLoads, t.1.val≠244 ∧ t.1.val≠245 := by
    intro t ht; simp only [rowLoads,List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl|rfl|rfl <;> decide
  have load := loads_path rowLoads m sp low checked
  obtain ⟨f,read⟩ := loaded rowLoads m sp low valid (by decide)
  let x := evalBlock (loads rowLoads) m
  have l : x 160=left := (read (160,12) (by decide)).trans lp
  have r : x 161=right := (read (161,13) (by decide)).trans rp
  have n : x 162=stride := (read (162,2) (by decide)).trans width
  have ir : x 154=i := (f 154 (by decide)).trans li
  have jr : x 155=j := (f 155 (by decide)).trans ri
  let tr : List Merge.Words.Instruction := [.mul 163 154 162 i stride,.add 160 160 163 left (i*stride),
    .mul 163 155 162 j stride,.add 161 161 163 right (j*stride)]
  have ok : Merge.Words.valid w {160,161,163} tr x := by
    simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,l,r,n,ir,jr]; omega
  obtain ⟨safe,fm,eq⟩ := Merge.Words.trace (by change 256<w.hi; omega) ok
  change safeBlock w rowMath x at safe
  change writesIn {160,161,163} rowMath x at fm
  change evalBlock rowMath x=_ at eq
  let y := evalBlock rowMath x
  have coords : y 160=((left+i*stride : ℕ):ℤ) ∧ y 161=((right+j*stride : ℕ):ℤ) := by
    change evalBlock rowMath x 160=_ ∧ evalBlock rowMath x 161=_
    rw [eq]; simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply]
  have fg := f.union_trans (evalBlock_frame fm)
  have spill : y 244=s := (fg 244 (by decide)).trans sp
  have t2 : y 242=2 := (fg 242 (by decide)).trans two
  have legal : ∀ t ∈ pairs, t.2.val≠245 ∧ s+t.1<w.hi ∧ bits (y t.2.val) ≤ (w.env 0).width := by
    intro t ht; simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> dsimp
    · exact ⟨by decide,by omega,coords.1 ▸ Merge.Rank.address_word w lfit⟩
    · exact ⟨by decide,by omega,coords.2 ▸ Merge.Rank.address_word w rfit⟩
    · rw [t2]; exact ⟨by decide,by omega,Merge.Rank.address_word w (by omega : 2≤w.hi)⟩
  have put := stores_path pairs y spill low legal
  obtain ⟨h,values⟩ := saved pairs y spill low (fun t ht => (legal t ht).1) (by decide)
  let z := evalBlock (stores pairs) y
  have bans := block_frame (D := {4,25,178}) pendingFlags z (by decide)
  have uf : safeBlock w pendingFlags z := by
    have w₁ : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1≤w.hi)
    simp [pendingFlags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,show bits 0=0 by rfl,w₁]; omega
  let u := evalBlock pendingFlags z
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ load (Steps.block _ safe)) put) (Steps.block _ uf)
  have unchanged (j : ℕ) (hi : 257 < j) := bans j (by simp; omega)
  refine ⟨u,run,((fg.union_trans h).union_trans bans).mono ?_,⟨(unchanged _ (by omega)).trans ((values (5,160) (by decide)).trans coords.1),
    (unchanged _ (by omega)).trans ((values (6,161) (by decide)).trans coords.2),(unchanged _ (by omega)).trans ((values (4,Machine.two) (by decide)).trans t2),
    ?_,?_,?_⟩⟩
  · intro j hj; simp [pendingWrites,pendingRegs,loadWrites,rowLoads,loadReg,storeWrites,pairs] at hj ⊢; tauto
  all_goals simp [u,pendingFlags,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.Terminal.Seek
