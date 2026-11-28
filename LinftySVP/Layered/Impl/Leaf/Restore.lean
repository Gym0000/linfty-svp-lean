import LinftySVP.Layered.Impl.Leaf.End
import LinftySVP.Layered.Impl.Leaf.Workspace

/-! Restore the parent break after the list guard, and publish the physical
success or stop packet at the original pointer. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Restore

open Algorithm Structured Model Kit Workspace

private def reclaim : Ops :=
  [.const 13 1,.load 12 0,.add 12 12 13,.add 12 0 12,.store 1 12]
def breakCode : Text := block reclaim
def breakWrites : Finset ℕ := {12,13,257}

theorem break_path {w : Window} {m : Memory} {p : ℕ} (room : w.ptr+p+1 ≤ w.hi)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (head : m w.ptr = p) :
    let u := evalBlock reclaim m
    Steps w breakCode m u 5 ∧ SameOutside breakWrites m u ∧ u 257 = (w.ptr+p+1 : ℕ) := by
  have above := w.above
  let tr : List Merge.Words.Instruction :=
    [.lit 13 1,.load 12 0 w.ptr p,.add 12 12 13 p 1,.add 12 0 12 w.ptr (p+1),
      .store 1 12 257 (w.ptr+(p+1))]
  have valid : Merge.Words.valid w breakWrites tr m := by
    simp [tr,breakWrites,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
      Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,base,brk,head,
      show w.ptr ≠ 13 by omega] <;> omega
  obtain ⟨safe,owned,read⟩ := Merge.Words.trace (by (change 256 < _; omega)) valid
  change safeBlock w reclaim m at safe
  change writesIn breakWrites reclaim m at owned
  change evalBlock reclaim m = _ at read
  refine ⟨Steps.block _ safe,evalBlock_frame owned,?_⟩
  rw [read]
  simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply,Nat.add_assoc]

private def headOps : Ops := [.const 192 0,.add 16 209 192,.sub 14 192 5]
private def failed : Ops := [.const 9 0,.const 18 0,.const 21 1]
private def success : Ops := [.mul 18 179 9,.const 21 2,.add 21 18 21]
private def tail : Text := .ifPos 14 (block failed) (block success)
def setup : Text := .seq (block headOps) tail
def code : Text := .seq setup leafEnd
private def prepWrites : Finset ℕ := {9,14,16,18,21,192,ctl}

private theorem seal_path {w : Window} {m : Memory} {src : ℕ} {tag : ℤ}
    (source : m 209 = src) (status : m 5 = tag)
    (space : ctl < w.hi) (bound : src ≤ w.hi) (width : bits tag ≤ (w.env 0).width) :
    let u := evalBlock headOps m
    Steps w (block headOps) m u 3 ∧ SameOutside {14,16,192} m u ∧ u 16 = src ∧ u 14 = -tag := by
  have head : 256 < w.hi := space
  have srcW : addressBits src ≤ (w.env 0).width := address_word bound
  have zero : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w headOps m := by
    simp [headOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,source,status,srcW,width,zero] <;> omega
  have wr : writesIn ({14,16,192} : Finset ℕ) headOps m := by
    simp [headOps,prepWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ safe,evalBlock_frame wr,by
    simp [headOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,source,status]⟩

private theorem success_path {w : Window} {m : Memory} {n len : ℕ}
    (stride : m 179 = (2*n : ℕ)) (count : m 9 = len) (room : ctl < w.hi)
    (strideFit : 2*n ≤ w.hi) (lenFit : len ≤ w.hi) (space : 2*n*len ≤ w.hi) :
    let u := evalBlock success m
    Steps w (block success) m u 3 ∧ SameOutside {18,21} m u ∧
      u 18 = (2*n*len : ℕ) ∧ u 21 = (2*n*len+2 : ℕ) := by
  let tr : List Merge.Words.Instruction :=
    [.mul 18 179 9 (2*n) len,.lit 21 2,.add 21 18 21 (2*n*len) 2]
  have valid : Merge.Words.valid w {18,21} tr m := by
    change 256 < w.hi at room
    simp [tr,prepWrites,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
      Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,
      stride,count,strideFit,lenFit,space] <;> omega
  obtain ⟨safe,fr,ev⟩ := Merge.Words.trace room valid
  change safeBlock w success m at safe
  change writesIn ({18,21} : Finset ℕ) success m at fr
  change evalBlock success m = _ at ev
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [ev]
  simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply]

private theorem failed_path {w : Window} {m : Memory} (room : ctl < w.hi) :
    let u := evalBlock failed m
    Steps w (block failed) m u 3 ∧ SameOutside {9,18,21} m u ∧ u 9 = 0 ∧ u 18 = 0 ∧ u 21 = 1 := by
  have h : 256 < w.hi := room
  have w0 : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := address_word (addr := 1) (by omega)
  have saf : safeBlock w failed m := by
    simp [failed,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,w0,w1] <;> omega
  have wr : writesIn ({9,18,21} : Finset ℕ) failed m := by
    simp [failed,prepWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  exact ⟨Steps.block _ saf,evalBlock_frame wr,by simp [failed,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]⟩

theorem setup_path {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (x : View a w d c) {m : Memory} (out : Answer (List (Vec a.n)))
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi)
    (src : m 209 = x.retained) (stride : m 179 = (2*a.n : ℕ))
    (count : ∀ xs, out = .ok xs → m 9 = xs.length)
    (fits : retainedLength out ≤ Lcap a.n) (status : m 5 = leafTag out)
    (data : Copy.Stored m x.retained (retainedWords out)) :
    ∃ u k, Steps w setup m u k ∧ k ≤ 9 ∧ SameOutside (footprint w) m u ∧
      EndInput w x.retained out u := by
  have left := x.retained_low
  have side := w.above
  have cap := x.child_room
  have endp := x.list_room fits
  have sourceFit : x.retained ≤ w.hi := by unfold View.dest at endp; omega
  have room : ctl < w.hi := by change 256 < _; omega
  have widthTag : bits (leafTag out) ≤ (w.env 0).width := by
    have h : (leafTag out).natAbs ≤ 5 := by cases out with
      | ok xs => change (0:ℤ).natAbs ≤ 5; decide
      | error e =>
        cases e
        · change 1 ≤ 5; decide
        · change 2 ≤ 5; decide
        · change 3 ≤ 5; decide
        · change 4 ≤ 5; decide
        · change 5 ≤ 5; decide
    exact (cast_bits_le h).trans (address_word (addr := 5) (by omega))
  obtain ⟨head,hf,read,negative⟩ := seal_path src status room sourceFit widthTag
  let s := evalBlock headOps m
  have negW : bits (s 14) ≤ (w.env 0).width := by
    rw [negative]; change (-(leafTag out)).natAbs.size ≤ _
    change (leafTag out).natAbs.size ≤ _ at widthTag
    simpa only [Int.natAbs_neg] using widthTag
  have region : prepWrites ⊆ footprint w :=
    (by decide : prepWrites ⊆ Finset.range 258).trans Finset.subset_union_left
  have guarded : ∃ u j, Steps w tail s u j ∧ j ≤ 6 ∧ SameOutside prepWrites s u ∧
      u 16 = x.retained ∧ u 9 = retainedLength out ∧ u 18 = (retainedWords out).length ∧ u 21 = (answerWords listWords out).length := by
    cases out with
    | error e =>
      have run := failed_path (w := w) (m := s) room
      have pos : 0 < s 14 := by
        rw [negative]
        change 0 < ((e.ctorIdx : ℤ)+1)
        positivity
      exact ⟨_,4,Steps.ifTrue pos room negW run.1,by decide,run.2.1.mono (by decide),(run.2.1 16 (by decide)).trans read,run.2.2.1,run.2.2.2.1,run.2.2.2.2⟩
    | ok xs =>
      have off : ¬0 < s 14 := by rw [negative]; change ¬0 < -(0:ℤ); decide
      have t : 2*a.n ≤ w.hi := by have := x.geom.coeffEnd; omega
      have count' : s 9 = xs.length := (hf 9 (by decide : 9 ∉ ({14,16,192} : Finset ℕ))).trans (count xs rfl)
      have len : 2*a.n*xs.length ≤ w.hi := by
        change x.dest xs.length+1 ≤ _ at endp
        unfold View.dest at endp; omega
      have l : xs.length ≤ w.hi := (Nat.le_mul_of_pos_left _ (by have := a.valid.1; omega : 0 < 2*a.n)).trans len
      obtain ⟨run,fr,size,full⟩ := success_path ((hf 179 (by decide)).trans stride) count' room t l len
      let u := evalBlock success s
      have fc : SameOutside prepWrites s (u.update ctl 1) := (fr.mono (by decide)).update (by decide) 1
      have bytes : (retainedWords (.ok xs)).length = 2*a.n*xs.length := by
        have m := listWords_length xs
        change (retainedWords (.ok xs)).length+1 = _ at m
        omega
      have output : (answerWords listWords (.ok xs)).length = 2*a.n*xs.length+2 := by
        simp [answerWords,listWords_length]; omega
      refine ⟨_,6,Steps.ifFalse off room negW run,le_rfl,fc,?_,?_,?_,?_⟩
      · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using (fr 16 (by decide)).trans read
      · simpa [Finsupp.update_apply,show ctl = 256 from rfl,retainedLength] using
          (fr 9 (by decide : 9 ∉ ({18,21} : Finset ℕ))).trans count'
      · simpa [Finsupp.update_apply,show ctl = 256 from rfl,bytes] using size
      · simpa [Finsupp.update_apply,show ctl = 256 from rfl,output] using full
  obtain ⟨u,k,last,kb,uf,source,len,num,headSize⟩ := guarded
  have stay := (hf.mono (by decide : ({14,16,192} : Finset ℕ) ⊆ prepWrites)).trans uf
  refine ⟨u,3+k,head.seq last,by omega,stay.mono region,
    ⟨(stay 0 (by decide)).trans base,(stay 1 (by decide)).trans brk,(stay 2 (by decide)).trans top,
     (stay 5 (by decide)).trans status,len,source,
     num,headSize,?_⟩⟩
  intro i hi
  exact (stay _ (by (simp [prepWrites,show ctl = 256 from rfl]; omega))).trans (data i hi)

end LinftySVP.Layered.Main.Impl.Leaf.Restore
