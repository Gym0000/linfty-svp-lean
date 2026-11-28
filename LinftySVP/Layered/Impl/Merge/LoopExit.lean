import LinftySVP.Layered.Impl.Merge.BodyText
import LinftySVP.Layered.Impl.Merge.Advance
import LinftySVP.Layered.Impl.Basic.Model

/-! The abstract output is determined by the physical tag, length, and
initialized output slices. Rewriting the input packet at loop exit preserves it. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.LoopExit
open Algorithm Structured Kit Model
open scoped Classical

abbrev AnswerAt (A : Instance) := Answer (List (Vec A.n))
def raw (A : Instance) (m : Memory) :=
  if m 66 < 0 then [m 66] else 0::m 63::readArray m A.output ((m 63).toNat*(2*A.n))

def decoded (A : Instance) (m : Memory) : AnswerAt A :=
  if h : ∃ x : AnswerAt A, answerWords listWords x = raw A m then Classical.choose h else .error .work

private theorem array {m p xs} (h : Frame.Stored m p xs) : readArray m p xs.length = xs := by
  apply List.ext_getElem
  · simp [readArray]
  · intro i hi _
    simpa only [readArray,List.getElem_ofFn] using h i (by simpa [readArray] using hi)

theorem raw_eq {A : Instance} {acc stop m} (h : Cursor.Closed A acc stop m) :
    raw A m = Cursor.finishWords stop acc := by
  cases stop with
  | some e =>
    have tag := h.status
    change m 66= -((e.ctorIdx+1:ℕ):ℤ) at tag
    rw [raw,ite_eq_left (by (rw [tag]; omega)),tag]; rfl
  | none =>
    have tag : m 66=0 := h.status
    have eq := array h.stored.memory
    rw [Buffer.length] at eq
    simp only [raw,tag,lt_self_iff_false,ite_false,h.count,Int.toNat_natCast,eq,Cursor.finishWords,Cursor.answer,
      answerWords,listWords,List.length_reverse,Buffer.words]

theorem decoded_eq {A : Instance} {acc stop m} (h : Cursor.Closed A acc stop m) :
    decoded A m = Cursor.answer stop acc := by
  have eqn := raw_eq h
  have found : ∃ x : AnswerAt A, answerWords listWords x=raw A m := ⟨_,eqn.symm⟩
  rw [decoded,dite_eq_left found]
  exact Basic.answerWords_injective Basic.listWords_injective ((Classical.choose_spec found).trans eqn)

def closed (A : Instance) (m : Memory) := ∃ acc stop, Cursor.Closed A acc stop m

def owed (A : Instance) (m : Memory) := Costs.emit A*(m 63).toNat+20

theorem owed_at {A : Instance} {acc stop m} (h : Cursor.Closed A acc stop m) :
    owed A m=Costs.emit A*acc.length+20 := by rw [owed,h.count,Int.toNat_natCast]

theorem execute (s : Image) (A : Instance) {acc stop m} (h : Cursor.Closed A acc stop m) :
    ∃ z, Steps A.w (BodyText.loop s) m z 3 ∧ SameOutside (footprint A.w) m z ∧ Cursor.Closed A acc stop z := by
  have high := A.w.above
  have room : ctl < A.w.hi := by have := h.packet.room; change 256 < _; omega
  exact ⟨_,Steps.whileDone (r:=(4:Machine.Reg)) (by change ¬ 0 < m 4; rw [h.guard]; decide) room (h.guard ▸ Nat.zero_le _),
    (SameOutside.refl _ m).update (by simp [footprint,show ctl=256 from rfl]) 1,Cursor.closed_control h⟩

theorem finish {A : Instance} (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) (m : Memory) (exit : closed A m) :
    ∃ z k, Steps A.w Machine.finish m z k ∧ k ≤ owed A m ∧ SameOutside (footprint A.w) m z ∧
      PacketData A.w (answerWords listWords (decoded A m)) z := by
  obtain ⟨acc,stop,done⟩ := exit
  obtain ⟨z,k,p,limit,f,ret⟩ := Cursor.finish m acc stop sz fit done
  rw [decoded_eq done,owed_at done]
  refine ⟨_,_,p,?_,f,ret⟩
  rw [Buffer.length] at limit
  unfold Costs.emit
  rw [show 16*A.n*acc.length = 8*(acc.length*(2*A.n)) by ring]
  exact limit

end LinftySVP.Layered.Main.Impl.Merge.LoopExit
