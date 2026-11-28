import LinftySVP.Layered.Impl.Terminal.SeekPending
import LinftySVP.Layered.Impl.Terminal.Light

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination

def probeOps : Ops := Machine.idAt 155 146 141 ++ [.add 159 147 155,.load 159 159,.sub 155 155 150,
  Machine.mov 160 157,.const 161 0,.add 162 159 160]
def probeRegs : Finset ℕ := {155,159,160,161,162,235}

theorem light_probe {w : Window} {m : Memory} (records masks L pos right x y : ℕ)
    (ri : m 141=pos) (rs : m 146=records) (ms : m 147=masks) (left : m 150=L) (maskL : m 157=x)
    (zero : m 240=0) (one : m 241=1) (two : m 242=2) (high : 257<records)
    (order : records+2*pos+1 < masks) (fit : masks+(L+right) < w.hi) (mw : x+y ≤ w.hi)
    (id : m (records+2*pos+1)=((L+right : ℕ):ℤ)) (mask : m (masks+(L+right))=(y : ℤ)) :
    let u := evalBlock probeOps m
    Steps w (block probeOps) m u 10 ∧ SameOutside probeRegs m u ∧ u 155=(right : ℤ) ∧ Light.StateData u y x 0 := by
  let tr : List Merge.Words.Instruction := [.mul 235 141 242 pos 2,.add 235 146 235 records (pos*2),
    .add 235 235 241 (records+2*pos) 1,.load 155 235 (records+2*pos+1) (L+right),
    .add 159 147 155 masks (L+right),.load 159 159 (masks+(L+right)) y,.sub 155 155 150 (L+right) L,
    .add 160 157 240 x 0,.lit 161 0,.add 162 159 160 y x]
  have old (i : ℕ) (h : i ≤ 256) : records+2*pos+1 ≠ i := by omega
  have off (i : ℕ) (h : i ≤ 256) : masks+(L+right) ≠ i := by omega
  have ok : Merge.Words.valid w probeRegs tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,probeRegs,ri,rs,ms,left,maskL,zero,one,two,id,mask,Nat.mul_comm pos 2,old,off] <;> omega
  obtain ⟨safe,fr,eqn⟩ := Merge.Words.trace (by change 256<w.hi; omega) ok
  change safeBlock w probeOps m at safe
  change writesIn probeRegs probeOps m at fr
  change evalBlock probeOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_,?_⟩ <;> rw [eqn]
  all_goals first | constructor | skip
  all_goals simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,
    Finsupp.update_apply,two]

def skipOps := [.add 141 141 Machine.one]++Machine.saveSlot Machine.Slot.position 141
def skipWrites (s : ℕ) : Finset ℕ := {141,245,s+25}

theorem skip_right {w : Window} {m : Memory} {s pos : ℕ} (sp : m 244=s) (one : m 241=1) (rank : m 141=pos)
    (low : 257<s) (space : s+25 < w.hi) (next : pos+1 ≤ w.hi) :
    let u := evalBlock skipOps m
    Steps w (block skipOps) m u 4 ∧ SameOutside (skipWrites s) m u ∧ u 141=((pos+1 : ℕ):ℤ) ∧ u (s+25)=((pos+1 : ℕ):ℤ) := by
  let ops : Ops := [.add 141 141 Machine.one]
  let v := evalBlock ops m
  have pw : addressBits pos ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have w₁ : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1≤w.hi)
  have safe : safeBlock w ops m := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,rank,one,pw,w₁]; omega
  have f := block_frame (D := {141}) ops m (by decide)
  have out : v 141=((pos+1 : ℕ):ℤ) := by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,rank,one]
  obtain ⟨save,g,val⟩ := DirectoryBank.save (i := 25) 141 (by decide) ((f 244 (by decide)).trans sp) out low space
    (Merge.Rank.address_word w next)
  rw [show skipOps=ops++Machine.saveSlot 25 141 from rfl,Merge.Signed.eval_append]
  exact ⟨Merge.Sequence.blocks _ _ (Steps.block _ safe) save,(f.union_trans g).mono (by intro i hi; simp [skipWrites] at hi ⊢; tauto),
    (g 141 (by simp; omega)).trans out,val⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek
