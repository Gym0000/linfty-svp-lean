import LinftySVP.Layered.Impl.Terminal.CoordinateHalts
import LinftySVP.Layered.Impl.Terminal.Masks

/-! The two signed jumps in coordinate produce the half-open digit. Both
equalities at the boundary and both compiler transfers are covered. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Termination

def outsideDigit (a b : ℤ) : ℕ := if -b ≤ a ∧ a < b then 0 else 1

theorem digit_eq {n : ℕ} (ell : ℚ) (x : Vec n) (i : Fin n) :
    outsideDigit (2*(x i).num*(ell.den : ℤ)) (ell.num*((x i).den : ℤ)) =
      (Search.Terminal.category (Model.inside ell) x i).val := by
  have correct := Masks.inside_integer ell (x i)
  by_cases h : -ell/2 ≤ x i ∧ x i < ell/2
  · simp [outsideDigit,Search.Terminal.category,Model.inside,h,correct.mp h]
  · simp [outsideDigit,Search.Terminal.category,Model.inside,h,correct.mpr.mt h]

theorem mask_choice {w : Window} {m : Memory} {a b : ℤ} {q : ℕ} (x : m 122=a) (y : m 123=b) (low : m 124= -b-a)
    (mask : m 127=(q : ℤ)) (one : m 241=1) (room : 256 < w.hi)
    (aw : bits a ≤ (w.env 0).width) (bw : bits b ≤ (w.env 0).width)
    (lw : bits (-b-a) ≤ (w.env 0).width) (uw : bits (b-a) ≤ (w.env 0).width)
    (qw : bits (q : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w maskTest m u k ∧ k ≤ 8 ∧ SameOutside coordRegs m u ∧
      u 127=((q+outsideDigit a b : ℕ):ℤ) := by
  have reg : ctl < w.hi := room
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have qn : addressBits q ≤ (w.env 0).width := by simpa using qw
  have add (v : Memory) (read : v 127=(q : ℤ)) (inc : v 241=1) :
      Steps w (.atom (.add 127 127 Machine.one)) v (v.update 127 ((q+1 : ℕ):ℤ)) 1 := by
    simpa [Named.Op.lower,bank,Op.eval,read,inc] using Steps.atom (w := w) (m := v) (.add (127 : Fin 256) 127 Machine.one)
      (by intro r h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,read,inc,qn,w1]; omega)
  by_cases under : a < -b
  · have on : 0 < m 124 := by omega
    have yes (other : Text) := Steps.ifTrue (r := (124 : Fin 256)) (b := other) on reg (low ▸ lw) (add m mask one)
    refine ⟨_,1+1,yes _,by decide,(SameOutside.refl coordRegs m).update (by decide) _,?_⟩
    simp [outsideDigit,show ¬ -b ≤ a by omega]
  · let v := m.update 124 (b-a)
    have cmp : Steps w (.atom (.sub 124 123 122)) m v 1 := by
      simpa [v,Named.Op.lower,bank,Op.eval,x,y] using Steps.atom (w := w) (m := m) (.sub (124 : Fin 256) 123 122)
        (by intro r h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,x,y,aw,bw]; omega)
    have f : SameOutside coordRegs m v := (SameOutside.refl _ _).update (a := 124) (by decide) _
    have neg : ¬0 < m 124 := by omega
    have bnd : bits (v 124) ≤ (w.env 0).width := by simpa [v] using uw
    have upper : v 124=b-a := by simp [v]
    by_cases inside_ : a < b
    · have go := Steps.ifTrue (r := (124 : Fin 256)) (b := .atom (.add 127 127 Machine.one)) (by change 0 < v 124; omega) reg bnd (Steps.skip w v)
      have test := Steps.ifFalse (r := (124 : Fin 256)) (a := .atom (.add 127 127 Machine.one)) neg reg (low ▸ lw) (cmp.seq go)
      exact ⟨_,_,test,by decide,f.update (by decide) 1,by simp [v,outsideDigit,show -b ≤ a by omega,inside_,mask,Finsupp.update_apply,show ctl=256 by rfl]⟩
    · have plus := add v (by simp [v,Finsupp.update_apply,mask]) (by simp [v,Finsupp.update_apply,one])
      have go := Steps.ifFalse (r := (124 : Fin 256)) (a := .skip) (by change ¬0 < v 124; omega) reg bnd plus
      have test := Steps.ifFalse (r := (124 : Fin 256)) (a := .atom (.add 127 127 Machine.one)) neg reg (low ▸ lw) (cmp.seq go)
      exact ⟨_,_,test,by decide,((f.update (a := 127) (by decide) _).update (by decide) 1).update (by decide) 1,
        by simp [outsideDigit,inside_,Finsupp.update_apply,show ctl=256 by rfl]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Label
