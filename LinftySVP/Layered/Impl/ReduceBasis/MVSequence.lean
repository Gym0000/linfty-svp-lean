import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel

theorem Physical.congr_text {a b : Text} {m u : Memory} (h : Physical a m u)
    (same : ∀ pc, fragment ctl (lowered a) pc=fragment ctl (lowered b) pc) : Physical b m u := by
  have size : (lowered a).size=(lowered b).size := by simpa using congrArg List.length (same 0)
  obtain ⟨budget,exec⟩ := h
  refine ⟨budget,?_⟩
  intro w fit
  obtain ⟨k,st,bound⟩ := exec w fit
  refine ⟨k,?_,bound⟩
  intro s hm
  obtain ⟨v,mem,pc,live,go⟩ := st s hm
  exact ⟨v,mem,by simpa [size] using pc,live,fun P alive atPC L hi =>
    go P alive ((same s.pc).symm ▸ atPC) L (by simpa [size] using hi)⟩

theorem fragment_append (xs ys : List Text) (pc : ℕ) :
    fragment ctl (lowered (seqs (xs++ys))) pc =
      fragment ctl (lowered (seqs xs)) pc ++ fragment ctl (lowered (seqs ys)) (pc+(lowered (seqs xs)).size) := by
  induction xs generalizing pc with
  | nil => simp [seqs,lowered,Named.Stmt.lower,Stmt.size,fragment,locations]
  | cons x xs ih =>
    change fragment ctl (.seq (lowered x) (lowered (seqs (xs++ys)))) pc =
      fragment ctl (.seq (lowered x) (lowered (seqs xs))) pc ++
        fragment ctl (lowered (seqs ys)) (pc+((lowered x).size+(lowered (seqs xs)).size))
    simp only [fragment_seq,ih,List.append_assoc,Nat.add_assoc]

theorem Physical.append {xs ys : List Text} {a b c : Memory} (x : Physical (seqs xs) a b)
    (y : Physical (seqs ys) b c) : Physical (seqs (xs++ys)) a c :=
  (x.seq y).congr_text (fun pc => (fragment_seq ..).trans (fragment_append xs ys pc).symm)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
