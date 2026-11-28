import LinftySVP.Layered.Impl.Terminal.Navigate
import LinftySVP.Layered.Impl.Terminal.ReportTransaction

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit
open private Termination.accommodates Termination.enlarge from LinftySVP.Layered.Impl.Terminal.RawPath

theorem FuelPath.negative {r : Fin 256} {a b : Text} {m u : Memory} {k : ℕ} (run : FuelPath b m u k)
    (off : ¬0 < m r.val) : FuelPath (.ifPos r a b) m (u.update ctl 1) (1+k+2) := by
  obtain ⟨w,h⟩ := run
  obtain ⟨hi,wd,ctl_,val⟩ := Termination.accommodates w (m r.val)
  exact ⟨_,Steps.ifFalse off ctl_ val (Termination.enlarge h hi wd)⟩

theorem FuelPath.append_skip {a b : Text} {m u : Memory} {k : ℕ} (p : FuelPath (.seq a b) m u k) :
    FuelPath (.seq a (.seq b .skip)) m u k := by
  obtain ⟨w,h⟩ := p
  refine ⟨w,Merge.Sequence.transport ?_ h⟩
  intro pc
  simp only [lowered,Named.Stmt.lower,fragment_seq,show ∀ p, fragment ctl .skip p=[] from fun _ => rfl,List.append_nil]

theorem next_gate {w : Window} {m : Memory} {len phase : ℕ} (base : m 0=w.ptr) (head : m w.ptr=(len : ℤ))
    (val : m (w.ptr+len+1+4)=(phase : ℤ)) (small : phase ≤ 2) (capacity : w.ptr+len+1+4 < w.hi) :
    let s := w.ptr+len+1
    let out := evalBlock Report.testOps m
    Steps w (block Report.testOps) m out 11 ∧ SameOutside phaseRegs m out ∧ Bootstrap.Restored s out ∧ out 120=(phase : ℤ) ∧
      out 121=(phase : ℤ)-1 := by
  let s := w.ptr+len+1
  have high := w.above; have lo : 257 < s := by dsimp [s]; omega
  obtain ⟨a,f,R⟩ := DirectoryBank.restore base head (by omega)
  have word : bits (phase : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  obtain ⟨b,g,read⟩ := DirectoryBank.load 120 R.spill ((f _ (by simp; omega)).trans val) lo capacity word
  let v := evalBlock (Machine.loadSlot 120 4) (evalBlock Machine.restore m)
  have get : v 120=(phase : ℤ) := read
  have c : v 241=1 := (g 241 (by decide)).trans R.one
  let ops : Ops := [.sub 121 120 Machine.one]
  have pw : addressBits phase ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have good : safeBlock w ops v := by simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,get,c,one,pw]; omega
  have h := block_frame (D := {121}) ops v (by decide)
  have run := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ a b) (Steps.block _ good)
  have eqn : evalBlock Report.testOps m=evalBlock ops v := by rw [Report.testOps,Merge.Signed.eval_append,Merge.Signed.eval_append]
  rw [eqn]
  have keep (i : ℕ) (ne : i ∉ ({245,120,121}:Finset ℕ)) := (g.union_trans h) i
    (by simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ne ⊢; tauto)
  exact ⟨run,((f.union_trans g).union_trans h).mono (by decide),⟨(keep 240 (by decide)).trans R.zero,
    (keep 241 (by decide)).trans R.one,(keep 242 (by decide)).trans R.two,(keep 243 (by decide)).trans R.three,
    (keep 244 (by decide)).trans R.spill⟩,(h 120 (by decide)).trans get,
    by simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,get,c]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
