import LinftySVP.Layered.Impl.Terminal.RadixScatter
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal
open private Sort.count_one from LinftySVP.Layered.Impl.Terminal.RadixCount

theorem count_cell {w : Window} (m : Memory) (p acc : ℕ) (x : Radix.Record) (D : ℤ) (lo : 257 < p)
    (src : m 152=p) (value : m p=x.key) (cnt : m 154=acc) (div : m 151=D) (one : m 241=1) (two : m 242=2)
    (room : p < w.hi) (size : acc ≤ w.hi) (kw : bits x.key ≤ (w.env 0).width) (dw : bits D ≤ (w.env 0).width) :
    ∃ u k, Steps w countBody m u k ∧ k ≤ 8 ∧ SameOutside countRegs m u ∧
      u 152=((p+2 : ℕ):ℤ) ∧ u 154=((acc+if Radix.digit D x=0 then 1 else 0 : ℕ):ℤ) := by
  let tr : List Signed.Line := [.load 155 152 p x.key,.div 156 155 151 x.key D,.mod 156 156 242 (x.key/D) 2,.add 152 152 242 p 2]
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have aw : addressBits p ≤ (w.env 0).width := Rank.address_word w room.le
  have sw : addressBits acc ≤ (w.env 0).width := Rank.address_word w size
  have s₂ : bits (2 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have s₁ : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have quot := (Implementation.bits_ediv_le x.key D).trans kw
  have valid : Signed.valid w {152,155,156} tr m := by
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,src,value,div,two,kw,dw,quot,s₂,aw] <;> omega
  obtain ⟨safe,f,replay⟩ := Signed.trace (by change 256 < w.hi; omega) valid
  change safeBlock w readBit m at safe; change writesIn {152,155,156} readBit m at f; change evalBlock readBit m=_ at replay
  let t := evalBlock readBit m
  have digit : t 156=Radix.digit D x := by
    dsimp only [t]; rw [replay]
    simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Radix.digit]
  have keep := evalBlock_frame f
  have read : t 154=(acc : ℤ) := (keep 154 (by decide)).trans cnt
  have lit : t 241=1 := (keep 241 (by decide)).trans one
  have go : ∃ u k, Steps w countBody m u k ∧ k ≤ 8 := by
    rcases Radix.digit_cases D x with zero|unit
    · have add : Steps w (.atom (.add 154 154 Machine.one)) t (t.update 154 ((acc+1 : ℕ):ℤ)) 1 := by
        simpa [Named.Op.lower,bank,Op.eval,read,lit] using Steps.atom (w := w) (m := t) (.add (154 : Fin 256) 154 Machine.one)
          (by intro r bad; cases bad) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,read,lit,s₁,sw]; omega)
      have flag := digit.trans zero
      have pick := Steps.ifFalse (r := (156 : Fin 256)) (a := .skip) (by change ¬0 < t 156; omega) top
        (show bits (t 156) ≤ _ from flag ▸ Nat.zero_le _) add
      exact ⟨_,_,(Steps.block _ safe).seq (pick.seq (Steps.skip w _)),by decide⟩
    · have flag := digit.trans unit
      have pick := Steps.ifTrue (r := (156 : Fin 256)) (b := .atom (.add 154 154 Machine.one)) (by change 0 < t 156; omega)
        top (show bits (t 156) ≤ _ from flag ▸ s₁) (Steps.skip w t)
      exact ⟨_,_,(Steps.block _ safe).seq (pick.seq (Steps.skip w _)),by decide⟩
  obtain ⟨u,k,path,b⟩ := go
  obtain ⟨v,j,raw,_,fr,ptr,sum⟩ := Sort.count_one m p acc x D lo src value cnt div one two
  obtain ⟨_,trace⟩ := raw.realize
  obtain rfl := ReduceBasis.ArrayKernel.uniqueMemory path trace
  exact ⟨u,k,path,b,fr,ptr,sum⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
