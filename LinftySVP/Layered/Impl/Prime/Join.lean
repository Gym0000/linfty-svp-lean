import LinftySVP.Layered.Impl.Prime.Prepare

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

theorem place_equiv {w s t m u k} (path : Steps w s m u k)
    (same : ∀ pc, fragment ctl (lowered s) pc = fragment ctl (lowered t) pc) : Steps w t m u k := by
  have size := congrArg List.length (same 0)
  simp only [fragment_length] at size
  intro x hx
  obtain ⟨z,data,pc,live,actual⟩ := path x hx
  exact ⟨z,data,pc.trans (congrArg (x.pc+·) size),live,fun prog run inside L enough =>
    actual prog run (by rwa [same]) L (by rwa [size])⟩

private theorem append_fragment (xs ys : List Text) (pc : ℕ) :
    fragment ctl (lowered (sequence (xs++ys))) pc =
    fragment ctl (lowered (sequence xs)) pc ++ fragment ctl (lowered (sequence ys)) (pc+(lowered (sequence xs)).size) := by
  induction xs generalizing pc with
  | nil => change _ = [] ++ _; simp [sequence,Named.Stmt.lower,Stmt.size]
  | cons t ts ih =>
    change fragment ctl (.seq (lowered t) (lowered (sequence (ts++ys)))) pc =
      fragment ctl (.seq (lowered t) (lowered (sequence ts))) pc ++ _
    rw [fragment_seq,fragment_seq,ih,List.append_assoc]
    change _ = _ ++ (_ ++ fragment ctl (lowered (sequence ys)) (pc+((lowered t).size+(lowered (sequence ts)).size)))
    rw [Nat.add_assoc]

theorem join_sequence {w xs ys m v u i j} (f : Steps w (sequence xs) m v i) (g : Steps w (sequence ys) v u j) :
    Steps w (sequence (xs++ys)) m u (i+j) := by
  apply place_equiv (f.seq g)
  intro pc; change fragment ctl (.seq _ _) _ = _; rw [fragment_seq,append_fragment]

theorem associate {w a b c m v k} (p : Steps w (.seq (.seq a b) c) m v k) :
    Steps w (.seq a (.seq b c)) m v k := by
  apply place_equiv p
  intro pc
  simp [Named.Stmt.lower,fragment_seq,Stmt.size,Nat.add_assoc,List.append_assoc]

end LinftySVP.Layered.Main.Impl.Prime.Prepare
