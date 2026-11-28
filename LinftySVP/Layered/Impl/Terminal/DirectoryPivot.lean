import LinftySVP.Layered.Impl.Terminal.DirectoryBank
import LinftySVP.Layered.Impl.Terminal.DirectoryInput

/-! The beginning of prepareLabels, from the original digit table to the
chosen pivot and its signed Bézout coefficient in the parent spill. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Kit Model

def pivotHead : Ops := Machine.loadSlot 6 Machine.Slot.modulus ++ Machine.loadSlot 15 Machine.Slot.digits ++
  [.const 9 1,.const 10 0]
def pivotTail : Ops := Machine.saveSlot Machine.Slot.pivot 17 ++ Machine.saveSlot Machine.Slot.bezout 34 ++ [Machine.mov 181 17]
def pivotParts := [block pivotHead,Gamma.Pivot.code,block pivotTail]
def pivotRegs : Finset ℕ := {6,9,10,15,181,245} ∪ Gamma.Pivot.writes
def pivotWrites (s : ℕ) := pivotRegs ∪ {s+40,s+41}

theorem pivot_regs : pivotRegs ⊆ Finset.Ico 3 257 := by decide

private theorem head_path {w : Window} {p s base : ℕ} {m : Memory}
    (spill : m 244=s) (modulus : m (s+33)=p) (digits : m (s+32)=base)
    (low : 257 < s) (room : s+33 < w.hi) (space : base ≤ w.hi) (width : bits (p : ℤ) ≤ (w.env 0).width) :
    ∃ u, Steps w (block pivotHead) m u 8 ∧ SameOutside ({6,9,10,15,245} : Finset ℕ) m u ∧
      u 6=(p : ℤ) ∧ u 15=(base : ℤ) ∧ u 9=1 ∧ u 10=0 := by
  obtain ⟨first,f,mod⟩ := DirectoryBank.load 6 spill modulus low room width
  obtain ⟨second,g,ptr⟩ := DirectoryBank.load 15 ((f 244 (by decide)).trans spill)
    ((f _ (by simp; omega)).trans digits) low (by omega) (Merge.Rank.address_word w space)
  let lit : Ops := [.const 9 1,.const 10 0]
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe (v : Memory) : safeBlock w lit v := by
    simp [lit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,w1,show bits 0=0 by rfl]; omega
  have writes (v : Memory) : writesIn {9,10} lit v := by simp [lit,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let x := evalBlock (Machine.loadSlot 15 32) (evalBlock (Machine.loadSlot 6 33) m)
  have last := Steps.block lit (safe x)
  have h := evalBlock_frame (writes x)
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ first second) last
  refine ⟨_,run,((f.union_trans g).union_trans h).mono (by decide),(h 6 (by decide)).trans ((g 6 (by decide)).trans mod),
    (h 15 (by decide)).trans ptr,?_,?_⟩ <;>
    simp [lit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private theorem tail_path {w : Window} {s j : ℕ} {v : ℤ} {m : Memory}
    (spill : m 244=s) (zero : m 240=0) (index : m 17=j) (coeff : m 34=v) (low : 257 < s)
    (room : s+41 < w.hi) (jb : j ≤ w.hi) (width : bits v ≤ (w.env 0).width) :
    ∃ u, Steps w (block pivotTail) m u 7 ∧ SameOutside ({245,181,s+40,s+41} : Finset ℕ) m u ∧
      u 181=(j : ℤ) ∧ u (s+40)=(j : ℤ) ∧ u (s+41)=v := by
  obtain ⟨a,f,val⟩ := DirectoryBank.save (i := 40) 17 (by decide) spill index low (by omega) (Merge.Rank.address_word w jb)
  have keep (i : ℕ) (h : i < 245) := f i (by simp; omega)
  obtain ⟨b,g,out⟩ := DirectoryBank.save (i := 41) 34 (by decide) ((keep 244 (by decide)).trans spill)
    ((keep 34 (by decide)).trans coeff) low room width
  have same (i : ℕ) (h : i < 245) := (g i (by simp; omega)).trans (keep i h)
  let v' := evalBlock (Machine.saveSlot 41 34) (evalBlock (Machine.saveSlot 40 17) m)
  have z : v' 240=0 := (same 240 (by decide)).trans zero
  have idx : v' 17=(j : ℤ) := (same 17 (by decide)).trans index
  have jw : addressBits j ≤ (w.env 0).width := Merge.Rank.address_word w jb
  have safe : safeBlock w [Machine.mov 181 17] v' := by
    simp [Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,idx,z,jw,
      show bits 0=0 by rfl]; omega
  have fr : writesIn {181} [Machine.mov 181 17] v' := by simp [writesIn,Machine.mov,Named.Op.lower,bank,Op.writeAddress]
  have h := evalBlock_frame fr
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ a b) (Steps.block _ safe)
  refine ⟨_,run,((f.union_trans g).union_trans h).mono (by intro i hi; simp at hi ⊢; tauto),?_,
    (h _ (by simp; omega)).trans ((g _ (by simp; omega)).trans val),(h _ (by simp; omega)).trans out⟩
  change (evalBlock [Machine.mov 181 17] v') 181=(j : ℤ)
  simp [Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,idx,z]

theorem pivot_path {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b m}
    (pg : Page a w d z xs ys b m) (dom : TerminalAt r a d z xs ys)
    {s : ℕ} (hs : s=Frame.spill (.terminal (a := a) d z xs ys b) w)
    (rest : Bootstrap.Restored s m) (room : s+41 < w.hi)
    (width : bits (d.gamma.p : ℤ) ≤ (w.env 0).width) :
    ∃ (j : Fin a.n) (u : Memory) (k : ℕ), pivot d.gamma.u=some j ∧ Steps w (Machine.seqs pivotParts) m u k ∧
      k ≤ 7*a.n+45+30*d.gamma.p.size ∧ SameOutside (pivotWrites s) m u ∧
      u 181=(j.val : ℤ) ∧ u (s+40)=(j.val : ℤ) ∧ u (s+41)=Nat.gcdA (d.gamma.u j) d.gamma.p := by
  subst s
  let p := Request.terminal (a := a) d z xs ys b
  let s := Frame.spill p w
  change s+41 < w.hi at room
  change Bootstrap.Restored s m at rest
  have above := w.above
  have low : 257 < s := by dsimp [s,Frame.spill]; omega
  have cap : Layout.digits w a.n+a.n ≤ s := by
    dsimp [s,Frame.spill,p]
    rw [payload_length]
    unfold Layout.digits Layout.prime Layout.mat fixedWords dataWords
    nlinarith
  have addr : 256 < Layout.digits w a.n := by unfold Layout.digits Layout.prime; omega
  obtain ⟨_,vals,j,pivotEq⟩ := Label.terminal_pivot dom
  obtain ⟨v,head,ff,pr,base,one,zero⟩ := head_path rest.spill
    (pg.wire ⟨(33,154),d.gamma.p⟩ (by simp [Layout.wireBindings]))
    (pg.wire ⟨(32,155),Layout.digits w a.n⟩ (by simp [Layout.wireBindings])) low (by omega) (by omega) width
  have tab : Gamma.Pivot.Table v (Layout.digits w a.n) d.gamma.u :=
    ⟨zero,one,base,fun i => (ff _ (by simp; omega)).trans ((original_tables pg.packet).2 i)⟩
  obtain ⟨u,k,scan,cost,g,found,bez,small⟩ := Gamma.Pivot.run pivotEq tab pr addr (by omega) vals width
  have unchanged (i : ℕ) (first : i ∉ ({6,9,10,15,245} : Finset ℕ)) (next : i ∉ Gamma.Pivot.writes) :=
    (g i next).trans (ff i first)
  have bw : bits (Nat.gcdA (d.gamma.u j) d.gamma.p) ≤ (w.env 0).width :=
    (Nat.size_le_size (by rwa [← bez] : (Nat.gcdA (d.gamma.u j) d.gamma.p).natAbs ≤ d.gamma.p)).trans width
  have ji := j.isLt
  obtain ⟨t,tail,h,idx,pi,co⟩ := tail_path ((unchanged 244 (by decide) (by decide)).trans rest.spill)
    ((unchanged 240 (by decide) (by decide)).trans rest.zero) found bez low room (by omega) bw
  refine ⟨j,t,_,pivotEq,head.seq (scan.seq (tail.seq (Steps.skip w t))),?_,
    ((ff.union_trans g).union_trans h).mono ?_,idx,pi,co⟩
  · have := Nat.size_le_size (vals j).le; omega
  · intro i hi
    simp only [pivotWrites,pivotRegs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    tauto

end LinftySVP.Layered.Main.Impl.Terminal.Directory
