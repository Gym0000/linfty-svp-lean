import LinftySVP.Layered.Impl.Terminal.RawBank
import LinftySVP.Layered.Impl.Merge.Signed

/-! For unconditional termination the field operands may be arbitrary.
Each coordinate still appends one binary mask digit and consumes one count. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit
open private Machine.coordinate from LinftySVP.Layered.Impl.Terminal.Index

def arithmeticOps : Ops := [.load 115 110,.add 116 110 Machine.one,.load 116 116,.load 117 111,
  .add 118 111 Machine.one,.load 118 118,.load 119 112,.mul 120 115 118,.mul 121 117 116,.sub 120 120 121,
  .mul 121 116 118,.mul 120 120 119,.mul 120 120 114,.mul 113 113 121,.add 113 113 120,.mul 114 114 121,
  .mul 122 115 126,.mul 122 122 Machine.two,.mul 123 125 116,.sub 124 Machine.zero 123,.sub 124 124 122]
def maskTest : Text := .ifPos 124 (.atom (.add 127 127 Machine.one)) (.seq (.atom (.sub 124 123 122))
  (.ifPos 124 .skip (.atom (.add 127 127 Machine.one))))
def advanceCoords : Ops := [.add 110 110 Machine.two,.add 111 111 Machine.two,.add 112 112 Machine.one]
def coordRegs := Finset.Ico 110 128 ∪ {ctl}
def coordWrites := insert 128 (insert ctl coordRegs)

private theorem mask_step (m : Memory) (q : ℕ) (mask : m 127=q) (one : m 241=1) :
    ∃ u k bit, RawPath maskTest m u k ∧ k ≤ 8 ∧ SameOutside coordRegs m u ∧ bit ≤ 1 ∧ u 127=((q+bit : ℕ) : ℤ) := by
  have add (v : Memory) (mask' : v 127=q) (one' : v 241=1) :
      RawPath (.atom (.add 127 127 Machine.one)) v (v.update 127 ((q+1 : ℕ) : ℤ)) 1 := by
    simpa [Named.Op.lower,bank,Op.eval,mask',one'] using RawPath.atom v (.add 127 127 Machine.one) (by intro d h; cases h)
  by_cases on : 0 < m 124
  · exact ⟨_,_,1,.yes (r := (124 : Fin 256)) on (add m mask one),by decide,
      (SameOutside.refl coordRegs m).update (a := 127) (by decide) _,by decide,by simp⟩
  · let v := m.update 124 (m 123-m 122)
    have sub : RawPath (.atom (.sub 124 123 122)) m v 1 := by
      simpa [v,Named.Op.lower,bank,Op.eval] using RawPath.atom m (.sub 124 123 122) (by intro d h; cases h)
    have f : SameOutside coordRegs m v := (SameOutside.refl _ _).update (a := 124) (by decide) _
    by_cases pos : 0 < v 124
    · exact ⟨_,_,0,.no (r := (124 : Fin 256)) on (sub.seq (.yes (r := (124 : Fin 256)) pos (.skip v))),by decide,
        f.update (by decide) 1,by simp [v,Finsupp.update_apply,show ctl=256 by rfl,mask]⟩
    · have tail := RawPath.no (r := (124 : Fin 256)) (a := .skip) pos (add v (by simp [v,Finsupp.update_apply,mask]) (by simp [v,Finsupp.update_apply,one]))
      refine ⟨_,_,1,.no (r := (124 : Fin 256)) on (sub.seq tail),by decide,
        ((f.update (a := 127) (by decide) _).update (by decide) 1).update (by decide) 1,by decide,?_⟩
      simp [Finsupp.update_apply,show ctl=256 by rfl]

theorem coordinate_step (m : Memory) (q : ℕ) (mask : m 127=q) (one : m 241=1) (two : m 242=2) :
    ∃ u k bit, RawPath Machine.coordinate m u k ∧ k ≤ 33 ∧ SameOutside coordRegs m u ∧ bit ≤ 1 ∧
      u 127=((2*q+bit : ℕ) : ℤ) := by
  let ops := arithmeticOps++[Named.Op.mul (127 : Fin 256) 127 Machine.two]
  let x := evalBlock ops m
  have head := raw_block ops m (by decide)
  have frame : SameOutside coordRegs m x := block_frame ops m (by decide)
  have f := block_frame (D := Finset.Ico 113 125) arithmeticOps m (by decide)
  have q' : x 127=((2*q : ℕ) : ℤ) := by
    change evalBlock (arithmeticOps++_) m 127=_
    rw [Merge.Signed.eval_append]
    simp [evalBlock,Named.Op.lower,bank,Op.eval,(f 127 (by decide)).trans mask,(f 242 (by decide)).trans two,mul_comm]
  obtain ⟨v,k,bit,test,b,g,bb,val⟩ := mask_step x (2*q) q' ((frame 241 (by decide)).trans one)
  have last := raw_block advanceCoords v (by decide)
  have kept := block_frame (D := Finset.Ico 110 113) advanceCoords v (by decide)
  exact ⟨_,_,bit,head.seq (test.seq (last.seq (.skip _))),by change 22+(k+(3+0)) ≤ 33; omega,
    (frame.trans g).trans (kept.mono (by decide)),bb,(kept 127 (by decide)).trans val⟩

theorem coordinates_bounded (n : ℕ) (m : Memory) (count : m 128=n) (mask : m 127=0) (one : m 241=1) (two : m 242=2) :
    ∃ (u : Memory) (k q : ℕ), RawPath (Machine.counted 128 Machine.coordinate) m u k ∧ k ≤ 37*n+3 ∧
      SameOutside coordWrites m u ∧ u 127=(q : ℤ) ∧ q < 2^n := by
  let I := fun i (v : Memory) => v 242=2 ∧ ∃ q : ℕ, v 127=(q : ℤ) ∧ q<2^i
  have stable (i : ℕ) (v : Memory) (a : ℕ) (z : ℤ) (addr : a=(128 : Fin 256).val ∨ a=ctl)
      (h : I i v) : I i (v.update a z) := by
    rcases addr with rfl|rfl <;> simpa [I,Finsupp.update_apply,show ctl=256 by rfl] using h
  have go (i : ℕ) (_ : i<n) (v : Memory) (h : I i v) (_ : v 128=((n-i : ℕ) : ℤ)) (o : v 241=1) :
      ∃ u k, RawPath Machine.coordinate v u k ∧ k ≤ 33 ∧ SameOutside coordRegs v u ∧ I (i+1) u := by
    obtain ⟨t,q,mask,fit⟩ := h
    obtain ⟨u,k,bit,run,b,fr,bb,out⟩ := coordinate_step v q mask o t
    exact ⟨u,k,run,b,fr,(fr 242 (by decide)).trans t,2*q+bit,out,by rw [pow_succ]; omega⟩
  obtain ⟨u,k,run,b,fr,_,q,val,bq⟩ := raw_counted (r := 128) n 33 I (by decide) (by decide) (by decide)
    stable go ⟨two,0,mask,by decide⟩ count one
  exact ⟨u,k,q,run,b,fr,val,bq⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
