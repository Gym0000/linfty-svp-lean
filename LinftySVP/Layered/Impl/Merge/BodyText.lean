import LinftySVP.Layered.Impl.Merge.Work
import LinftySVP.Layered.Impl.Prime.Execution

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.BodyText
open Algorithm Structured Kit

abbrev budget (s : Image) := Work.budgetText s
abbrev limit (s : Image) := Named.Stmt.seq prepareMergeLimit (.seq (s.call .mergeLimit (s.part .guard)) receiveMergeLimit)
abbrev visit (s : Image) := Image.whenLive (.seq Machine.test (Image.whenLive (limit s)))
abbrev body (s : Image) := Named.Stmt.seq Machine.query (.seq (budget s) (.seq (visit s) Machine.next))
abbrev loop (s : Image) := Named.Stmt.whilePos (4:Machine.Reg) (body s)

private theorem assoc (a b c : Text) : Sequence.Equivalent (.seq (.seq a b) c) (.seq a (.seq b c)) := by
  intro p
  simp [Named.Stmt.lower,fragment_seq,Stmt.size,Nat.add_assoc,List.append_assoc]

theorem grouped (s : Image) :
    Sequence.Equivalent (.seq (.seq Machine.query (budget s)) (.seq (visit s) Machine.next)) (body s) :=
  assoc Machine.query (budget s) (.seq (visit s) Machine.next)

theorem join {a b c : Text} {w m u z i j} (ab : Steps w (.seq a b) m u i) (cd : Steps w c u z j) :
    Steps w (.seq a (.seq b c)) m z (i+j) := Sequence.transport (assoc a b c) (ab.seq cd)

def transport {α : Type} {w a b m K} {μ : PMF α} {read : Memory → α} {post : Memory → Prop}
    (eqn : Sequence.Equivalent a b) (path : Prime.Execution w a m K μ read post) :
    Prime.Execution w b m K μ read post := by
  let ret := path.exec
  let run : Returning ctl (lowered b) (· = m) := {
    law := ret.law
    bound := ret.bound
    within := ret.within
    return_pc := by intro s hs v hv; rw [← Sequence.size eqn]; exact ret.return_pc s hs v hv
    running := ret.running
    correct := by intro P s fuel hs on placed limit; exact ret.correct P s fuel hs on (by rwa [eqn s.pc]) limit }
  exact ⟨run,path.bounded,path.after,path.distribution,
    fun L s hs on bound v hv => path.time L s hs on (by rwa [Sequence.size eqn]) v hv,
    fun L P s hs on placed bound cells width hc hw => path.prefix L P s hs on (by rwa [eqn s.pc])
      (by rwa [Sequence.size eqn]) cells width hc hw⟩

end LinftySVP.Layered.Main.Impl.Merge.BodyText
