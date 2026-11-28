import LinftySVP.Layered.Impl.Terminal.Masks
import LinftySVP.Layered.Impl.Terminal.Next

/-! The actual light-group cross test. Two bits are read per pass, and the
loop stops early as soon as both residual masks are zero. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Light
open Algorithm Structured Model Kit Merge Search Search.Terminal

def ops : Ops := [.emod 163 159 Machine.two,.emod 164 160 Machine.two,.mul 163 163 164,.add 161 161 163,
  .ediv 159 159 Machine.two,.ediv 160 160 Machine.two,.add 162 159 160]
def code : Text := .whilePos 162 (block ops)
def writes : Finset ℕ := {159,160,161,162,163,164,ctl}

open private Machine.lightRow Machine.pending Machine.nextRow from LinftySVP.Layered.Impl.Terminal.Next

theorem lightRow_text :
    Machine.lightRow = .seq (.atom (.sub 156 152 141)) (.ifPos 156
      (Machine.seqs [block (Machine.idAt 155 146 141 ++ [.add 159 147 155,.load 159 159,
        .sub 155 155 150,Machine.mov 160 157,.const 161 0,.add 162 159 160]),code,
        .ifPos 161 (block ([.add 141 141 Machine.one] ++ Machine.saveSlot Machine.Slot.position 141))
          Machine.pending]) Machine.nextRow) := rfl

structure StateData (m : Memory) (x y acc : ℕ) : Prop where
  right : m 159 = x
  left : m 160 = y
  count : m 161 = acc
  guard : m 162 = ((x+y : ℕ) : ℤ)
  two : m 242 = 2

private def annotated (x y acc : ℕ) : List Words.Instruction :=
  [.mod 163 159 242 x 2,.mod 164 160 242 y 2,.mul 163 163 164 (x%2) (y%2),
   .add 161 161 163 acc (x%2*(y%2)),.div 159 159 242 x 2,.div 160 160 242 y 2,
   .add 162 159 160 (x/2) (y/2)]

private theorem bits_product (x y : ℕ) : x%2*(y%2) ≤ 1 := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul (show x%2 ≤ 1 by omega) (show y%2 ≤ 1 by omega)

private theorem step {w : Window} {m : Memory} {x y acc : ℕ} (h : StateData m x y acc)
    (room : ctl < w.hi) (args : x+y ≤ w.hi) (c : acc ≤ w.hi) :
    let u := evalBlock ops m
    Steps w (block ops) m u 7 ∧ SameOutside writes m u ∧
      StateData u (x/2) (y/2) (acc+x%2*(y%2)) := by
  obtain ⟨rx,ry,rc,_,two⟩ := h
  have bit := bits_product x y
  have cap : 256 < w.hi := room
  have xx := Nat.div_le_self x 2
  have yy := Nat.div_le_self y 2
  have ok : Words.valid w writes (annotated x y acc) m := by
    simp [annotated,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,writes,Finsupp.update_apply,rx,ry,rc,two]
    omega
  obtain ⟨safe,touched,replay⟩ := Words.trace room ok
  change safeBlock w ops m at safe
  change writesIn writes ops m at touched
  change evalBlock ops m = Words.replay (annotated x y acc) m at replay
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  rw [replay]
  constructor <;> simp [annotated,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,two]

private theorem control {m : Memory} {x y acc : ℕ} (h : StateData m x y acc) :
    StateData (m.update ctl 1) x y acc := by
  obtain ⟨a,b,c,d,e⟩ := h
  constructor <;> simp [Finsupp.update_apply,show ctl=256 by rfl,a,b,c,d,e]

theorem path {w : Window} (n x y acc : ℕ) {m : Memory} (h : StateData m x y acc)
    (room : ctl < w.hi) (wx : x < 2^n) (wy : y < 2^n) (args : x+y ≤ w.hi) (cost : acc+n ≤ w.hi) :
    ∃ u k, Steps w code m u k ∧ k ≤ 10*n+3 ∧ SameOutside writes m u ∧
      u 161 = ((acc+Masks.hits n x y : ℕ) : ℤ) := by
  have ctlIn : ctl ∈ writes := by simp [writes]
  have width : bits (m 162) ≤ (w.env 0).width := h.guard ▸ Rank.address_word w args
  induction n generalizing m x y acc with
  | zero =>
    have x0 : x=0 := by simpa using wx
    have y0 : y=0 := by simpa using wy
    have off : m 162 = 0 := by simpa [x0,y0] using h.guard
    exact ⟨_,3,Steps.whileDone (r := (162 : Fin 256)) (by change ¬0 < m 162; omega) room width,
      by simp,(SameOutside.refl _ m).update ctlIn 1,by
        simpa [Masks.hits,show ctl=256 by rfl,Finsupp.update_apply] using h.count⟩
  | succ n ih =>
    by_cases done : x+y=0
    · have x0 : x=0 := by omega
      have y0 : y=0 := by omega
      have hh : ∀ j, Masks.hits j 0 0 = 0 := by intro j; induction j <;> simp_all [Masks.hits]
      have off : m 162=0 := by simpa [done] using h.guard
      exact ⟨_,3,Steps.whileDone (r := (162 : Fin 256)) (by change ¬0 < m 162; omega) room width,
        by omega,(SameOutside.refl _ m).update ctlIn 1,by
          simpa [x0,y0,hh,show ctl=256 by rfl,Finsupp.update_apply] using h.count⟩
    · obtain ⟨run,fr,next⟩ := step h room args (by omega)
      let v := (evalBlock ops m).update ctl 1
      have part : StateData v (x/2) (y/2) (acc+x%2*(y%2)) := control next
      have fit (z : ℕ) (hz : z < 2^(n+1)) : z/2 < 2^n := by rw [pow_succ] at hz; omega
      have bit := bits_product x y
      have sub := Nat.add_le_add (Nat.div_le_self x 2) (Nat.div_le_self y 2)
      have wv : bits (v 162) ≤ (w.env 0).width := part.guard ▸ Rank.address_word w (sub.trans args)
      obtain ⟨u,k,tail,nk,keep,out⟩ := ih (x/2) (y/2) _ part (fit x wx) (fit y wy) (sub.trans args) (by omega) wv
      have on : 0 < m 162 := by rw [h.guard]; omega
      exact ⟨u,_,Steps.whileMore (r := (162 : Fin 256)) on room width run tail,by omega,
        (fr.update ctlIn 1).trans keep,by simpa [Masks.hits,Nat.add_assoc] using out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Light
