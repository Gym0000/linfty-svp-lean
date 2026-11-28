import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerLoose
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceFootprint

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort PointerChart

def marshal := seqs enterTexts
def restore (flag : Bool) := seqs (SlideInvoke.resumeTexts flag)
private def reg3 : ℕ × Value := (3,PointerChart.frame 0)
private def enterRow : Row := [reg3,(268,⟨.scratch,.any,false⟩)]
private def exitRow : Row := [reg3,(337,⟨.address,.any,false⟩)]
private def chartFor (t : Text) (s : Row) :=
  let a := inferBorrowed (fragment ctl (lowered t) 0) s
  PointerChart.pack a a.size.size 0 1
private def enterTree : PointerChart.Tree := eval% (chartFor marshal enterRow)
private def exitTree : Bool → PointerChart.Tree
  | false => eval% (chartFor (restore false) exitRow)
  | true => eval% (chartFor (restore true) exitRow)

theorem registerFrameRow {fp r : ℕ} {u : Memory} (hi : 257<fp) (reg : r≤256) (base : u r=(fp:ℤ)) :
    Row.Holds fp [(r,PointerChart.frame 0)] u := by
  intro i v mem _
  obtain ⟨rfl,rfl⟩ := (Prod.mk.injEq ..).mp (List.mem_singleton.mp mem)
  simpa [loc,reg,base] using valid_frame hi 0

theorem registerFieldRow {fp r slot : ℕ} {u : Memory} {z : ℤ} {floor : Floor}
    (hi : 257<fp) (reg : r≤256) (base : u r=(fp:ℤ)) (word : u (fp+slot)=z) (bound : floor.Valid fp z) :
    Row.Holds fp [(r,PointerChart.frame 0),(257+slot,⟨floor,.any,false⟩)] u := by
  intro i v mem small
  rcases List.mem_cons.mp mem with head|tail
  · exact registerFrameRow hi reg base i v (List.mem_singleton.mpr head) small
  · obtain ⟨rfl,rfl⟩ := (Prod.mk.injEq ..).mp (List.mem_singleton.mp tail)
    have atField : loc fp (257+slot)=fp+slot := by unfold loc; split <;> omega
    simpa [Value.Valid,Tag.Valid,atField,word] using bound

theorem enterFixed {u v w k} {fp cp : ℕ} (high : 257 < fp) (room : fp+96 ≤ cp)
    (base : u 3=(fp:ℤ)) (cursor : u (fp+11)=(cp:ℤ)) (st : Steps w marshal u v k) :
    PlacedFixed marshal u k := by
  apply borrowedFixed (T := enterTree.read) high (by decide +kernel) (by decide +kernel) _ st
  exact registerFieldRow (floor := .scratch) high (by decide) base cursor (by change (fp:ℤ)+96≤cp; omega)

private theorem resumePass (flag : Bool) : VisitAccess.verifyRows (borrowedAt (exitTree flag).read) 0
    (fragment ctl (lowered (restore flag)) 0)=true := by cases flag <;> decide +kernel
private theorem resumeQuiet (flag : Bool) : (fragment ctl (lowered (restore flag)) 0).all ShortBank.quiet=true := by
  cases flag <;> decide +kernel

theorem restoreFixed (flag : Bool) {u v w k} {fp cp : ℕ} (high : 257 < fp) (heap : 257 < cp)
    (base : u 3=(cp:ℤ)) (link : u (cp+80)=(fp:ℤ)) (st : Steps w (restore flag) u v k) :
    PlacedFixed (restore flag) u k := by
  apply borrowedFixed heap (resumeQuiet flag) (resumePass flag) _ st
  have atZero : (exitTree flag).read 0=exitRow := by cases flag <;> rfl
  rw [atZero]
  exact registerFieldRow (floor := .address) heap (by decide) base link (by change (258:ℤ)≤fp; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
