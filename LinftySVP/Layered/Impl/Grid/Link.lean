import LinftySVP.Layered.Impl.Gamma.Charge

/-! Regrouping a sequence of verified fragments leaves the counter, the
placement of every instruction and the stopped distribution identical. -/

namespace LinftySVP.Layered.Main.Impl.Grid.Link
open Algorithm Structured Kit

def Equiv (s t : Text) := ∀ pc, fragment ctl (lowered s) pc=fragment ctl (lowered t) pc

theorem Equiv.size {s t : Text} (h : Equiv s t) : (lowered s).size=(lowered t).size := by
  simpa only [fragment_length] using congrArg List.length (h 0)

@[simp] theorem size_seq (a b : Text) : (lowered (.seq a b)).size = (lowered a).size+(lowered b).size := rfl
@[simp] theorem size_skip : (lowered (.skip : Text)).size=0 := rfl
@[simp] theorem fragment_seq (a b : Text) (p : ℕ) :
    fragment ctl (lowered (.seq a b)) p = fragment ctl (lowered a) p ++ fragment ctl (lowered b) (p+(lowered a).size) :=
  Structured.fragment_seq ..
@[simp] theorem fragment_skip (p : ℕ) : fragment ctl (lowered (.skip : Text)) p=[] := rfl

theorem steps {w s t m u k} (h : Equiv s t) (path : Steps w s m u k) : Steps w t m u k := by
  intro st entry
  obtain ⟨v,mem,pc,live,run⟩ := path st entry
  refine ⟨v,mem,pc.trans (congrArg (st.pc+·) h.size),live,?_⟩
  intro prog on place L fit
  exact run prog on ((h st.pc).symm ▸ place) L (h.size ▸ fit)

theorem charged {w B s t m u k} (h : Equiv s t) (path : Gamma.Charge.Steps w B s m u k) :
    Gamma.Charge.Steps w B t m u k := by
  intro st entry
  obtain ⟨v,mem,pc,live,run⟩ := path st entry
  refine ⟨v,mem,pc.trans (congrArg (st.pc+·) h.size),live,?_⟩
  intro prog on place L fit
  exact run prog on ((h st.pc).symm ▸ place) L (h.size ▸ fit)

end LinftySVP.Layered.Main.Impl.Grid.Link
