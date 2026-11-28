import LinftySVP.Layered.Impl.Terminal.DirectoryBank
import LinftySVP.Layered.Impl.Terminal.DirectoryInput
import LinftySVP.Layered.Impl.Prime.MatrixCopy

/-! The denominator scan in makeDirectory. The counter starts at n² and
each pass consumes exactly one denominator of the unchanged original basis. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Denominators
open Algorithm Structured Kit Model Prime.Prepare
open private Machine.clearDen from LinftySVP.Layered.Impl.Terminal.Index
open private Prime.Prepare.product_entries from LinftySVP.Layered.Impl.Prime.Read

def scanOps : Ops := [.load 188 187,.mul 182 182 188,.add 187 187 Machine.two]
def scan : Text := Machine.counted 186 (block scanOps)
def regs : Finset ℕ := {182,186,187,188,ctl}

private structure Cursor (m : Memory) (p n acc : ℕ) : Prop where
  position : m 187=(p : ℤ)
  count : m 186=(n : ℤ)
  product : m 182=(acc : ℤ)
  one : m 241=1
  two : m 242=2

private theorem step {w : Window} {m : Memory} {p n acc den : ℕ}
    (c : Cursor m p (n+1) acc) (word : m p=(den : ℤ)) (low : 257 < p)
    (room : p+2 ≤ w.hi) (len : n+1 ≤ w.hi)
    (wa : bits (acc : ℤ) ≤ (w.env 0).width) (wd : bits (den : ℤ) ≤ (w.env 0).width) :
    ∃ v, Steps w (.seq (block scanOps) (.atom (.sub 186 186 Machine.one))) m v 4 ∧
      SameOutside regs m (v.update ctl 1) ∧ Cursor (v.update ctl 1) (p+2) n (acc*den) := by
  obtain ⟨pos,cnt,ac,one,two⟩ := c
  let tr : List Merge.Signed.Line := [.load 188 187 p den,.mul 182 182 188 acc den,.add 187 187 242 p 2]
  have pw := Merge.Rank.address_word w (i := p) (by omega)
  have twoW := Merge.Rank.address_word w (i := 2) (by omega)
  change addressBits acc ≤ _ at wa
  change addressBits den ≤ _ at wd
  change addressBits p ≤ _ at pw
  change bits (2 : ℤ) ≤ _ at twoW
  have ok : Merge.Signed.valid w regs tr m := by
    simp [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.put,Merge.Signed.Line.dest,
      Merge.Signed.Line.value,Layered.Refines.Arithmetic.eval,regs,Finsupp.update_apply,pos,ac,two,word, *] <;> omega
  obtain ⟨safe,touch,eqn⟩ := Merge.Signed.trace (show 256 < w.hi by omega) ok
  change safeBlock w scanOps m at safe
  change writesIn regs scanOps m at touch
  let v := evalBlock scanOps m
  change v = Merge.Signed.replay tr m at eqn
  have vc : v 186=(n+1 : ℕ) ∧ v 241=1 ∧ v 242=2 ∧ v 182=((acc*den : ℕ) : ℤ) ∧ v 187=((p+2 : ℕ) : ℤ) := by
    rw [eqn]
    simp [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,Merge.Signed.Line.value,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,one,two,cnt]
  obtain ⟨cnt',one',two',out,ptr⟩ := vc
  have wv := Merge.Rank.address_word w len
  have w1 := Merge.Rank.address_word w (i := 1) (by omega)
  have sub : Steps w (.atom (.sub 186 186 Machine.one)) v (v.update 186 n) 1 := by
    simpa [Named.Op.lower,bank,Op.eval,cnt',one'] using
      Steps.atom (w := w) (m := v) (.sub (186 : Fin 256) 186 Machine.one) (by intro d h; cases h)
        (by simp [safeOp,Machine.one,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,cnt',one',w1] at *; omega)
  refine ⟨_,(Steps.block _ safe).seq sub,((evalBlock_frame touch).update (by simp [regs]) _).update (by simp [regs]) _,?_⟩
  constructor <;> simp [Finsupp.update_apply,show ctl=256 by rfl,ptr,out,one',two']

private theorem product_pos (qs : List ℚ) : 0 < (qs.map Rat.den).prod := by
  induction qs with | nil => decide | cons q qs ih => exact Nat.mul_pos q.den_pos ih

private theorem loop {w : Window} (qs : List ℚ) (p acc : ℕ) (m : Memory)
    (raw : Packet.Stored m p (pairs qs)) (c : Cursor m (p+1) qs.length acc)
    (low : 257 < p) (room : p+2*qs.length+1 ≤ w.hi) (ha : 0 < acc)
    (width : bits ((acc*(qs.map Rat.den).prod : ℕ) : ℤ) ≤ (w.env 0).width) :
    ∃ v, Steps w scan m v (7*qs.length+3) ∧ SameOutside regs m v ∧
      v 182=((acc*(qs.map Rat.den).prod : ℕ) : ℤ) := by
  have bankRoom : ctl < w.hi := by change 256 < _; omega
  have countW := c.count ▸ Merge.Rank.address_word w (i := qs.length) (by omega)
  induction qs generalizing p acc m with
  | nil =>
    have done := Steps.whileDone (r := (186 : Fin 256)) (m := m) (body := .seq (block scanOps) (.atom (.sub 186 186 Machine.one)))
      (by change ¬0 < m 186; rw [c.count]; simp) bankRoom countW
    exact ⟨_,done,(SameOutside.refl regs m).update (by simp [regs]) 1,by simpa [Finsupp.update_apply,show ctl=256 by rfl] using c.product⟩
  | cons q qs ih =>
    have read := Packet.head (Packet.right (xs := [q.num]) (Packet.left (xs := wordsQ q) (ys := pairs qs) raw))
    have tail : Packet.Stored m (p+2) (pairs qs) := Packet.right (xs := wordsQ q) raw
    have pos := product_pos qs
    have posq := q.den_pos
    have wholeWidth : (acc*(q.den*(qs.map Rat.den).prod)).size ≤ (w.env 0).width := width
    have small := Nat.le_mul_of_pos_right acc (Nat.mul_pos posq pos)
    have denLe := (Nat.le_mul_of_pos_right q.den pos).trans (Nat.le_mul_of_pos_left _ ha)
    have len : p+2*(qs.length+1)+1 ≤ w.hi := room
    obtain ⟨u,run,keep,next⟩ := step (w := w) c read (by omega) (by omega) (by omega)
      ((Nat.size_le_size small).trans wholeWidth) ((Nat.size_le_size denLe).trans wholeWidth)
    let t := u.update ctl 1
    have tail' : Packet.Stored t (p+2) (pairs qs) := fun i hi =>
      (keep _ (by simp [regs,show ctl=256 by rfl]; omega)).trans (tail i hi)
    obtain ⟨v,rest,last,out⟩ := ih (p+2) (acc*q.den) t tail' (by simpa [Nat.add_right_comm] using next)
      (by omega) (by omega) (Nat.mul_pos ha posq) (by rw [Nat.mul_assoc]; exact wholeWidth)
      (by rw [next.count]; exact Merge.Rank.address_word _ (by omega))
    have guard : 0 < m 186 := by rw [c.count]; simp
    have path := Steps.whileMore (r := (186 : Fin 256)) guard bankRoom countW run rest
    exact ⟨v,by simpa [scan,Machine.counted,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using path,
      keep.trans last,by simpa [Nat.mul_assoc] using out⟩

def headOps : Ops := [.mul 186 185 185,.const 182 1,.add 187 0 Machine.three]

theorem clear_path {a : Input} {w : Window} {s : ℕ} {m : Memory}
    (raw : Packet.Stored m (w.ptr+2) (pairs (entries a.B))) (base : m 0=w.ptr)
    (rest : Bootstrap.Restored s m) (dim : m (s+37)=a.n)
    (slots : 257 < s ∧ s+37 < w.hi) (room : w.ptr+2+2*(a.n*a.n)+1 ≤ w.hi)
    (sw : stdWidth a ≤ w.width) :
    ∃ v, Steps w Machine.clearDen m v (7*(a.n*a.n)+9) ∧
      SameOutside (insert 185 (insert 245 regs)) m v ∧ v 182=(denominator a.B : ℤ) := by
  have nle := Nat.le_mul_of_pos_right a.n a.valid.1
  have nw := Merge.Rank.address_word w (i := a.n) (by omega)
  obtain ⟨load,ff,n⟩ := DirectoryBank.load 185 rest.spill dim slots.1 slots.2 nw
  let x := evalBlock (Machine.loadSlot 185 Machine.Slot.dim) m
  have old (i : ℕ) (ne : i ≠ 245) (no : i ≠ 185) : x i=m i := ff i (by simp [ne,no])
  have xb := (old 0 (by decide) (by decide)).trans base
  have x3 := (old 243 (by decide) (by decide)).trans rest.three
  have wptr := Merge.Rank.address_word w (i := w.ptr) (by omega)
  have w3 := Merge.Rank.address_word w (i := 3) (by omega)
  have w1 := Merge.Rank.address_word w (i := 1) (by omega)
  change addressBits a.n ≤ _ at nw
  change addressBits w.ptr ≤ _ at wptr
  change bits (3 : ℤ) ≤ _ at w3
  change bits (1 : ℤ) ≤ _ at w1
  change x 185=(a.n : ℤ) at n
  have safe : safeBlock w headOps x := by
    simp [headOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,n,xb,x3,wptr,nw,w1,w3]; omega
  have fr : writesIn regs headOps x := by simp [headOps,writesIn,regs,Named.Op.lower,bank,Op.writeAddress]
  let u := evalBlock headOps x
  have frame := ff.union_trans (evalBlock_frame fr)
  have high := w.above
  have orig (i : ℕ) (hi : 257 < i) : u i=m i := frame i (by simp [regs,show ctl=256 by rfl]; omega)
  have cu : Cursor u (w.ptr+2+1) (entries a.B).length 1 := by
    constructor <;> simp [u,headOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xb,x3,n,entries_length,
      old 241 (by decide) (by decide),old 242 (by decide) (by decide),rest.one,rest.two] <;> omega
  obtain ⟨v,path,kept,result⟩ := loop (entries a.B) (w.ptr+2) 1 u
    (fun i hi => (orig _ (by omega)).trans (raw i hi)) cu (by omega)
    (by simpa only [entries_length] using room) (by decide) (by rw [Nat.one_mul,Prime.Prepare.product_entries]; exact (integer_widths sw).1)
  have begin := Merge.Sequence.blocks _ _ load (Steps.block _ safe)
  have whole := begin.seq (path.seq (Steps.skip w v))
  refine ⟨v,?_,(frame.union_trans kept).mono ?_,by simpa only [Nat.one_mul,Prime.Prepare.product_entries] using result⟩
  · change Steps w Machine.clearDen m v (3+3+(7*(entries a.B).length+3+0)) at whole
    rw [entries_length] at whole
    convert whole using 1 <;> omega
  · intro i hi
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Fin.val_natCast, Nat.reduceMod] at hi ⊢
    tauto

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Denominators
