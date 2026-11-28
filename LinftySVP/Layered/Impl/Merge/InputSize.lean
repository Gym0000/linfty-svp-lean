import LinftySVP.Layered.Impl.Merge.BitLength
import LinftySVP.Layered.Impl.Merge.Frame

/-! Recover the original binary input size from the frozen matrix prefix.
The scan is over signed numerators and positive denominators in wire order. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.InputSize
open Algorithm Structured Kit Model
open Implementation.MatrixParsing (matrixValues encoded)
open Machine (Reg)

def words (a : Input) := (matrixValues a.B).flatMap wordsQ
def tally (xs : List ℤ) := (xs.map bits).sum

theorem basis (a : Input) : wordsB a.B = (a.n : ℤ) :: words a := by
  simp [wordsB,words,matrixValues,List.flatMap,List.map_flatten,List.flatten_flatten,List.map_ofFn,wordsV,Function.comp_def]

theorem length (a : Input) : (words a).length = 2*(a.n*a.n) := by
  simp [words,List.length_flatMap,wordsQ,Implementation.MatrixParsing.matrixValues_length,Nat.mul_comm]

theorem value (a : Input) : a.S = 4*a.n.size+2+3*(a.n*a.n)+2*tally (words a) := by
  have measure (xs : List ℚ) : (encoded xs).length = 3*xs.length+2*tally (xs.flatMap wordsQ) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Implementation.MatrixParsing.encoded_cons,List.length_append,ih]
      simp [Preprocessing.Encoding.encRat_length,tally,wordsQ,bits,FasterSVP.RAM.bits]; omega
  change (FasterSVP.GDD26.encMat a.B).length = _
  rw [← Implementation.MatrixParsing.matrixValues_encoding]
  simp only [List.length_append,measure,Implementation.MatrixParsing.matrixValues_length,words,
    Preprocessing.NatEncoding.encNat_length,← Nat.size_eq_bits_len]
  omega

theorem packet_words {a : Input} {w m d j xs ys} (packet : PacketData w (Request.merge (a := a) d j xs ys).payload m) :
    Frame.Stored m (w.ptr+2) (words a) := by
  intro i hi
  have head := basis a
  simpa [Request.payload,head,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
    List.getElem_append_left,hi] using packet.word (1+i) (by simp [Request.payload,head]; omega)

def scanWrites : Finset ℕ := {81,82,84,85,215,216,ctl}
abbrev loadNext : Ops := [.load 85 81,.add 81 81 13]
abbrev body := Machine.chain [block loadNext,Machine.addBits 84 85]

private theorem scan {w : Window} (xs : List ℤ) (m : Memory) (p a : ℕ)
    (raw : Frame.Stored m p xs) (addr : m 81 = p) (count : m 82 = xs.length) (acc : m 84 = a)
    (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (high : 256 < p)
    (room : p+xs.length ≤ w.hi) (total : a+tally xs ≤ w.hi) (width : tally xs ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.countdown 82 body) m z k ∧ k ≤ 14*xs.length+5*tally xs+3 ∧
      SameOutside scanWrites m z ∧ z 84 = (a+tally xs : ℕ) := by
  have bankOK : ctl < w.hi := by change 256 < _; omega
  induction xs generalizing p m a with
  | nil =>
    have quit := Steps.whileDone (r := (82 : Reg)) (body := .seq body (.atom (.sub 82 82 13))) (m := m)
      (by change ¬0 < m 82; simp [count]) bankOK (by change bits (m 82) ≤ _; simp [count,show bits (0:ℤ)=0 from rfl])
    exact ⟨_,3,quit,by simp [tally],(SameOutside.refl _ m).update (by decide) 1,
      by simpa [tally,Finsupp.update_apply,show ctl = 256 from rfl] using acc⟩
  | cons x xs ih =>
    have sum : tally (x::xs) = bits x+tally xs := rfl
    have num := raw 0 (by simp)
    change m (p+0) = x at num
    rw [Nat.add_zero] at num
    have pw : addressBits p ≤ _ := Rank.address_word w (show p ≤ w.hi by omega)
    have oneW : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
    have nextW : bits ((xs.length:ℤ)+1) ≤ (w.env 0).width :=
      by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show xs.length+1 ≤ w.hi by simp at room; omega)
    have xw : bits x ≤ (w.env 0).width := by omega
    let u := evalBlock loadNext m
    have hs : safeBlock w loadNext m := by
      simp [loadNext,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
        memoryAddresses,operands,addr,num,one,pw,oneW,xw]; simp at room; omega
    have uf : SameOutside ({81,85}:Finset ℕ) m u := evalBlock_frame (ops := loadNext)
      (by simp [loadNext,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have uv : u 85 = x ∧ u 81 = (p+1 : ℕ) := by
      simp [u,loadNext,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addr,one,num]
    obtain ⟨v,j,add,jc,fr,more⟩ := BitLength.steps (w := w) 84 85 u a x (by decide) (by decide) (by decide)
      ((uf 12 (by decide)).trans zero) ((uf 13 (by decide)).trans one) ((uf 14 (by decide)).trans two)
      uv.1 ((uf 84 (by decide)).trans acc) bankOK xw (Rank.address_word w (by omega))
    have before := (uf.mono (show {81,85} ⊆ scanWrites by decide)).trans
      (fr.mono (show BitLength.writes 84 ⊆ scanWrites by decide))
    have v82 := (fr 82 (by decide)).trans ((uf 82 (by decide)).trans count)
    have vOne := (before 13 (by decide)).trans one
    have dec := Steps.atom (w := w) (m := v) (.sub (82:Reg) 82 13) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,v82,vOne,oneW,nextW]; omega)
    have decr : Steps w (.atom (.sub 82 82 13)) v (v.update 82 xs.length) 1 :=
      by simpa [Named.Op.lower,bank,Op.eval,v82,vOne] using dec
    let t := (v.update 82 (xs.length:ℤ)).update ctl 1
    have keep : SameOutside scanWrites m t := (before.update (by decide) _).update (by decide) _
    have clean (a : ℕ) (ne : a ≠ 82 ∧ a ≠ 256) : t a = v a := by simp [t,Finsupp.update_apply,ne.1,ne.2,show ctl = 256 from rfl]
    obtain ⟨z,k,rest,kc,f,out⟩ := ih t (p+1) (a+bits x) (fun i hi => by
      have old := raw (i+1) (by simpa using hi)
      rw [keep _ (by simp [scanWrites,show ctl = 256 from rfl]; omega)]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old)
      ((clean 81 (by decide)).trans ((fr 81 (by decide)).trans uv.2))
      (by simp [t,Finsupp.update_apply,show ctl = 256 from rfl]) ((clean 84 (by decide)).trans more)
      ((keep 12 (by decide)).trans zero) ((keep 13 (by decide)).trans one) ((keep 14 (by decide)).trans two)
      (by omega) (by simp at room; omega) (by omega) (by omega)
    have tr := Steps.whileMore (r := (82:Reg)) (m := m) (by change 0 < m 82; simp [count]) bankOK
      (by change bits (m 82) ≤ _; simpa [count] using nextW)
      (((Steps.block _ hs).seq (add.seq (Steps.skip w _))).seq decr) rest
    refine ⟨_,_,tr,?_,keep.trans f,?_⟩
    · change 1+(2+(j+0)+1)+2+k ≤ _; rw [sum,List.length_cons]; omega
    · simpa only [sum,Nat.add_assoc] using out

abbrev beginOps : Ops := [.const 80 0,.add 81 0 14,.mul 82 40 40]
abbrev counters : Ops := [.const 83 4,.mul 80 80 83,.add 80 80 14,.mul 83 82 15,.add 80 80 83,
  .mul 82 82 14,.const 84 0]
abbrev finish : Ops := [.mul 84 84 14,.add 80 80 84]
def writes := scanWrites ∪ {80,83}

theorem steps {w : Window} (a : Input) (m : Memory) (base : m 0 = w.ptr)
    (dim : m 40 = a.n) (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (three : m 15 = 3)
    (data : Frame.Stored m (w.ptr+2) (words a)) (room : w.ptr+2+(words a).length ≤ w.hi)
    (sizeAddr : a.S ≤ w.hi) (sizeWidth : a.S ≤ (w.env 0).width) :
    ∃ z k, Steps w Machine.inputSizeCode m z k ∧ k ≤ 34*a.S+24 ∧ SameOutside writes m z ∧ z 80 = a.S := by
  let n := a.n
  let bitsN := n.size
  let sq := n*n
  let baseSize := 4*bitsN+2+3*sq
  let digits := tally (words a)
  have size : a.S = baseSize+2*digits := value a
  have len : (words a).length = 2*sq := length a
  have high := w.above
  have nw : n.size ≤ a.S := by dsimp [baseSize,bitsN] at size; omega
  have nbound : n ≤ w.hi := by
    have : n ≤ sq := Nat.le_mul_of_pos_left _ a.valid.1
    omega
  have bankOK : 256 < w.hi := by omega
  let tr : List Words.Instruction := [.lit 80 0,.add 81 0 14 w.ptr 2,.mul 82 40 40 n n]
  let u := evalBlock beginOps m
  have good : Words.valid w {80,81,82} tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,
      Finsupp.update_apply,base,dim,two,n] <;> omega
  obtain ⟨safe,f,e⟩ := Words.trace bankOK good
  change u = _ at e
  have uf : SameOutside ({80,81,82}:Finset ℕ) m u := evalBlock_frame f
  have init : u 80 = 0 ∧ u 81 = (w.ptr+2 : ℕ) ∧ u 82 = sq := by
    rw [e]; simp [tr,sq,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply]
  have start := Steps.block beginOps safe
  obtain ⟨v,j,scanN,jc,vf,szN⟩ := BitLength.steps (w := w) 80 40 u 0 n (by decide) (by decide) (by decide)
    ((uf 12 (by decide)).trans zero) ((uf 13 (by decide)).trans one) ((uf 14 (by decide)).trans two)
    ((uf 40 (by decide)).trans dim) init.1 bankOK (nw.trans sizeWidth)
    (by change bits (↑(0+n.size) : ℤ) ≤ _; rw [Nat.zero_add]; exact Rank.address_word w (nw.trans sizeAddr))
  change v 80 = (0+bitsN : ℕ) at szN
  simp only [Nat.zero_add] at szN
  have prior : SameOutside writes m v := (uf.mono (by decide)).trans (vf.mono (by decide))
  have v14 := (prior 14 (by decide)).trans two
  have v15 := (prior 15 (by decide)).trans three
  let ct : List Words.Instruction := [.lit 83 4,.mul 80 80 83 bitsN 4,.add 80 80 14 (bitsN*4) 2,
    .mul 83 82 15 sq 3,.add 80 80 83 (bitsN*4+2) (sq*3),.mul 82 82 14 sq 2,.lit 84 0]
  let t := evalBlock counters v
  have baseline : bitsN*4+2+sq*3 = baseSize := by dsimp [baseSize]; ring
  have valid : Words.valid w {80,82,83,84} ct v := by
    simp [ct,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,
      Finsupp.update_apply,szN,((vf 82 (by decide)).trans init.2.2),v14,v15,baseline] <;> omega
  obtain ⟨cs,cw,ce⟩ := Words.trace bankOK valid
  change t = _ at ce
  have cf : SameOutside ({80,82,83,84}:Finset ℕ) v t := evalBlock_frame cw
  have vals : t 80 = baseSize ∧ t 82 = (words a).length ∧ t 84 = 0 := by
    rw [ce]; simp [ct,len,baseline,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,Nat.mul_comm]
  have ready := prior.trans (cf.mono (show {80,82,83,84} ⊆ writes by decide))
  obtain ⟨z,k,bodyRun,kc,zf,sum⟩ := scan (w := w) (words a) t (w.ptr+2) 0 (fun i hi =>
    (ready _ (by simp [writes,scanWrites,show ctl = 256 from rfl]; omega)).trans (data i hi))
    ((cf 81 (by decide)).trans ((vf 81 (by decide)).trans init.2.1)) vals.2.1 vals.2.2
    ((ready 12 (by decide)).trans zero) ((ready 13 (by decide)).trans one) ((ready 14 (by decide)).trans two)
    (by omega) room (by change 0+digits ≤ _; omega) (by change digits ≤ _; omega)
  have z14 := (zf 14 (by decide)).trans ((ready 14 (by decide)).trans two)
  have z80 := (zf 80 (by decide)).trans vals.1
  change z 84 = (0+digits : ℕ) at sum
  simp only [Nat.zero_add] at sum
  let endT : List Words.Instruction := [.mul 84 84 14 digits 2,.add 80 80 84 baseSize (digits*2)]
  have last : Words.valid w {80,84} endT z := by
    simp [endT,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,
      Words.Instruction.value,Finsupp.update_apply,sum,z14,z80] <;> omega
  obtain ⟨fs,fw,fe⟩ := Words.trace bankOK last
  change evalBlock finish z = _ at fe
  refine ⟨_,_,start.seq (scanN.seq ((Steps.block counters cs).seq (bodyRun.seq ((Steps.block finish fs).seq (Steps.skip w _))))),
    ?_,(ready.trans (zf.mono Finset.subset_union_left)).trans ((evalBlock_frame fw).mono (by decide)),?_⟩
  · change 3+(j+(7+(k+(2+0)))) ≤ _
    change j ≤ 5*bitsN+8 at jc
    change k ≤ 14*(words a).length+5*digits+3 at kc
    rw [len] at kc; dsimp only [baseSize] at size; omega
  · rw [fe]; simp [endT,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,size,Nat.mul_comm]

end LinftySVP.Layered.Main.Impl.Merge.InputSize
