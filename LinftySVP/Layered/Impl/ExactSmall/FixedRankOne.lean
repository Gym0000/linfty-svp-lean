import LinftySVP.Layered.Impl.ExactSmall.Fixed
import LinftySVP.Layered.Impl.ExactSmall.RankOne

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Fixed
open Algorithm Structured Kit C5 Preprocessing
open private RankOne.noSwap RankOne.sizeChange from LinftySVP.Layered.Impl.ExactSmall.RankOne

private theorem pass_rank_one {a : Input} (rank : a.n = 1) {w : Window} {m : Memory} {U : Change a.n}
    (p : PacketData w (Model.wordsB (applyChange a.B U)) m) :
    ∃ u k, Steps w pass m u k ∧ k+3 ≤ LLL.fee a.B U ∧ SameOutside (footprint w) m u ∧ LLL.returned a.B U w u := by
  let A := applyChange a.B U
  have above := w.above
  have room := p.room
  have below : w.ptr+1 < w.hi := by
    change w.ptr+(Model.wordsB A).length+1 ≤ _ at room
    rw [Clear.size_words,rank] at room
    omega
  have base := p.base
  have nreg : m (w.ptr+1) = 1 := by
    have h : m (w.ptr+1) = (a.n : ℤ) := p.word 0 (by simp [Model.wordsB])
    simpa [rank] using h
  have wp : addressBits w.ptr ≤ (w.env 0).width := ReduceBasis.addressWidth (by omega)
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := ReduceBasis.addressWidth (show 1 ≤ w.hi by omega)
  have tw : bits (2 : ℤ) ≤ (w.env 0).width := ReduceBasis.addressWidth (show 2 ≤ w.hi by omega)
  have aw : bits ((w.ptr : ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact ReduceBasis.addressWidth below.le
  have pa : ((w.ptr : ℤ)+1).toNat = w.ptr+1 := by omega
  have safe : safeBlock w test m := by
    simp (disch := omega) [test,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      ite_eq_right,memoryAddresses,operands,base,pa,nreg,show bits 0 = 0 from rfl]; omega
  let ds : Finset ℕ := {100,150,151,152,153,155,159,ctl}
  have wt : writesIn ds test m := by simp [ds,test,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let v := evalBlock test m
  have testVal : v 159 = 0 := by
    simp (disch := omega) [v,test,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,base,nreg,pa]
  have off : ¬0 < v 159 := by simp [testVal]
  let stop : Ops := [.const 100 0]
  have stopSafe : safeBlock w stop v := by
    simp [stop,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,show bits 0 = 0 from rfl]; omega
  have touched : writesIn ds stop v := by simp [ds,stop,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let u := (evalBlock stop v).update ctl 1
  have keep : SameOutside ds m u := (evalBlock_frame wt).trans ((evalBlock_frame touched).update (by decide) 1)
  have small : ds ⊆ footprint w := (show ds ⊆ Finset.range 258 by decide).trans Finset.subset_union_left
  have flag : u 100 = 0 := by
    simp [u,stop,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl = 256 from rfl]
  have path := Steps.ifFalse (r := (159 : Fin 256)) (a := general) off (by change 256 < _; omega)
    (testVal ▸ Nat.zero_le _) (Steps.block _ stopSafe)
  have data : PacketData w (Model.wordsB A) u := by
    refine ⟨(keep 0 (by decide)).trans p.base,(keep 1 (by decide)).trans p.brkReg,
      (keep 2 (by decide)).trans p.top,(keep 257 (by decide)).trans p.brk,p.room,
      (keep _ (by simp [ds,show ctl = 256 from rfl]; omega)).trans p.head,?_⟩
    intro j hj
    exact (keep _ (by simp [ds,show ctl = 256 from rfl]; omega)).trans (p.word j hj)
  refine ⟨_,_,(Steps.block _ safe).seq path,?_,keep.mono small,?_⟩
  · let W := C5.width a.B + C5.width A + C5.width (applyChange a.B (LLL.change a.B U)) +
      C5.width (FasterSVP.GDD26.intMatrixRat (LLL.change a.B U))
    change 13 ≤ 64*(W+2)^8
    have h := Nat.one_le_pow 8 (W+2) (by omega); omega
  · rcases a with ⟨n,B,h⟩
    change n = 1 at rank
    subst n
    simpa only [LLL.returned,LLL.change,RankOne.sizeChange,C5.combine,mul_one,RankOne.noSwap] using And.intro flag data

theorem pass_le_two {N : ℕ} (bound : N ≤ 2) : LLL.Pass N pass := by
  intro a small w m U _ _ _ p
  exact pass_rank_one (by have := a.valid.1; omega) p

end LinftySVP.Layered.Main.Impl.ExactSmall.Fixed
