import LinftySVP.Layered.Impl.Merge.Machine

/-! Regroup fixed sequences at the same program counter. Literal jump
targets, endpoint PC, running time and every placed prefix agree. -/
namespace LinftySVP.Layered.Main.Impl.Merge.Sequence
open Algorithm Structured Kit

def Equivalent (a b : Text) := ∀ pc, fragment ctl (lowered a) pc = fragment ctl (lowered b) pc

theorem size {a b : Text} (h : Equivalent a b) : (lowered a).size = (lowered b).size := by
  simpa using congrArg List.length (h 0)

theorem transport {w a b m u k} (eqn : Equivalent a b) (r : Steps w a m u k) : Steps w b m u k := by
  intro st hs
  obtain ⟨z,mem,pc,live,step⟩ := r st hs
  refine ⟨z,mem,by rwa [← size eqn],live,?_⟩
  intro P on place L bound
  exact step P on (by rwa [eqn st.pc]) L (by rwa [size eqn])

theorem chains (xs ys : List Text) : Equivalent (.seq (Machine.chain xs) (Machine.chain ys)) (Machine.chain (xs++ys)) := by
  intro p
  induction xs generalizing p with
  | nil => simp [Machine.chain,Named.Stmt.lower,fragment_seq,Stmt.size,fragment,locations]
  | cons x xs ih =>
    let a := lowered x
    let b := lowered (Machine.chain xs)
    let c := lowered (Machine.chain ys)
    change fragment ctl (.seq (.seq a b) c) p =
      fragment ctl (.seq a (lowered (Machine.chain (xs++ys)))) p
    have tail := ih (p+a.size)
    change fragment ctl (.seq b c) (p+a.size) = _ at tail
    rw [fragment_seq] at tail
    rw [fragment_seq,fragment_seq,fragment_seq,List.append_assoc,← tail]
    change _ ++ (_ ++ fragment ctl c (p+(a.size+b.size))) = _ ++ (_ ++ fragment ctl c (p+a.size+b.size))
    rw [Nat.add_assoc]

theorem append {w xs ys m u z i j} (h : Steps w (Machine.chain xs) m u i)
    (g : Steps w (Machine.chain ys) u z j) : Steps w (Machine.chain (xs++ys)) m z (i+j) :=
  transport (chains xs ys) (h.seq g)

private theorem atoms (xs : Ops) : Machine.chain (xs.map Named.Stmt.atom) = block xs := by
  induction xs with
  | nil => rfl
  | cons op xs ih => change Named.Stmt.seq _ (Machine.chain (xs.map _)) = Named.Stmt.seq _ (block xs); rw [ih]

theorem blocks {w m u z i j} (xs ys : Ops) (a : Steps w (block xs) m u i) (b : Steps w (block ys) u z j) :
    Steps w (block (xs++ys)) m z (i+j) := by
  rw [← atoms,List.map_append]
  exact append (by rwa [atoms]) (by rwa [atoms])

theorem child {w c : Window} {t m u k} (hi : c.hi = w.hi) (width : c.width = w.width) (path : Steps c t m u k) :
    Steps w t m u k := by
  intro s hs
  obtain ⟨z,mem,pc,running,run⟩ := path s hs
  refine ⟨z,mem,pc,running,?_⟩
  intro prog on place L lim
  obtain ⟨r,p,b⟩ := run prog on place L lim
  exact ⟨r,by simpa only [Window.env,hi,width] using p,by simpa only [Window.unit,Window.env,hi,width] using b⟩

end LinftySVP.Layered.Main.Impl.Merge.Sequence
