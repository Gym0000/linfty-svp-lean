import LinftySVP.Layered.Impl.ReduceBasis.TopFillScalars
import LinftySVP.Layered.Impl.ReduceBasis.KernPrefix
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern SlideVolume
open private SlideVolume.descriptor from LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeEntry

theorem volumePrepareB {T X K} (l : Layout K) (a : Grid K) (p m d k : ℕ) (hp : 257<p)
    (lim : Gram.limit p m d≤T) (kd : k≤d) (hX : T.size≤X) :
    BPath T X prepare (l.store (inputHeads p m d k) a) (l.store (heads p m d (d-k)) a) 15 := by
  let h := inputHeads p m d k
  let built := result ops h
  let out := heads p m d (d-k)
  have room := lim
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at room
  have hT : 257≤T := by omega
  have bounds : ArithWidths X ops h := by
    have e1 : (m:ℤ)*(2*(d:ℤ))=2*((m*d:ℕ):ℤ) := by push_cast; ring
    have e2 : (m:ℤ)*2=2*(m:ℤ) := by ring
    simp [ops,h,inputHeads,LLL.basicHeaders,ArithWidths,ArithWords,Arith.update,Arith.dst,Arith.val]
    bd_close
  have first := arithB (T := T) (X := X) l a ops h (by
    simp [ops,h,inputHeads,LLL.basicHeaders,defined,Arith.ready,Arith.update,Arith.dst,Function.update_apply]) hT bounds
  have test : built 22=some ((d : ℤ)-k) := by
    simp [built,h,ops,result,Arith.update,Arith.val,Arith.dst,inputHeads,LLL.basicHeaders]
  have c := conditionalB (r := Port.reg 22) (yes := .skip) (no := ArrayKernel.arithmetic [.lit 22 0])
    ((d : ℤ)-k) ((l.port built a _).trans test) (l.publicStore out a ctl (by simp [temps])) hT
      (bits_le (by omega) (by omega) hX) (S := 1)
  refine (first.seq (c ?_ ?_)).mono (by simp [ops])
  · intro pos
    refine ((BPath.skip (l.store built a)).weaken (headers_inc _ _ ?_)).mono (by omega)
    intro i z hz
    by_cases eq : i=22
    · subst i; simp [out,heads] at hz; rw [test]; congr 1; omega
    · exact SlideVolume.descriptor i z hz eq
  · intro off
    have zero := arithB (T := T) (X := X) l a [.lit 22 0] built (by simp [defined,Arith.ready]) hT
      (by simp [ArithWidths,ArithWords,FasterSVP.RAM.bits])
    refine zero.weaken (headers_inc _ _ ?_)
    intro i z hz
    by_cases eq : i=22
    · subst i; simp [out,heads] at hz; simp [result,Arith.update,Arith.val,Arith.dst]; omega
    · simpa [result,Arith.update,Arith.dst,eq] using SlideVolume.descriptor i z hz eq

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
