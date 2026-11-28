import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedChild
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveBranch
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourOpen

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

theorem moves_of_install {s : SlideOracleV2.Interface (@exactMV)} (provider : Placements.RelativeProvider₂ s) (install : PlacedInstallRuns) :
    MoveAccess s := by
  intro c v w fit u hu
  let l := v.layout
  let room := SlideArena.moveRoom (@exactMV) c.B v.U c.layout v.past v.i v.r v.dual v.hit
  obtain ⟨_,mw⟩ := c.page_geometry w fit
  have dw := (Nat.sub_le c.a.n c.j.val).trans_lt (show c.a.n<w.hi by omega)
  have rw := (Nat.le_add_left v.r v.i).trans_lt (v.inside.trans_lt dw)
  have hi : l.work+96<w.hi := by
    have r := v.primalRoom w fit
    change (if v.dual then SlideDualMove.child l.child else l.child).cp+96<w.hi at r
    cases flag : v.dual <;> simp only [flag,ite_true,Bool.false_eq_true,ite_false] at r
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) r
    · change SlideDualMove.work l.child+96+96<w.hi at r
      have lo : l.child.fp+96 ≤ SlideDualMove.work l.child := by let g := l.child; change g.fp+96≤SlideDualMove.work g; dual_layout g
      change l.work+96 ≤ _ at lo; omega
  obtain ⟨_,prepare⟩ := move_project_page c.reach c.j c.large c.fp c.high v.past v.i v.r v.dual v.inside
    v.U v.state room w fit
  obtain ⟨bw,pw⟩ := c.run_words w fit
  have branch := moveBranchP w (@exactMV) s (hi := SlideVisitV2.ceiling s c.hist) l c.B v.U v.i v.dual
    (SlideVisitV2.atMove (c.providers s) c.B v.U v.dual v.hit) hi (by omega) rw
    ((Nat.size_le_size v.ops).trans bw) ((Nat.size_le_size v.peak).trans pw) (chosenAtSite provider install c v w fit)
  obtain ⟨_,finish⟩ := move_finish_page v w fit
  obtain ⟨x,i,ent,_,_,state⟩ := (moveOpenP w l c.B v.U v.i v.dual (by omega) (by omega) dw rw) u hu
  obtain ⟨y,j,pre,_,_,ready⟩ := prepare x state
  obtain ⟨z,k,call,_,_,res⟩ := branch y ready
  obtain ⟨out,n,tail,_,_,_⟩ := finish z res.1
  exact ⟨out,i+(j+(k+n)),SlideLink.steps (SlideCalls.enterNested::SlideMove.allocs.map SlideFrame.Action.text) _
    (ent.seq (SlideLink.steps SlideMove.beforeTexts _ (pre.seq (SlideLink.steps (SlideVisitV2.branches s.code) _ (call.seq tail)))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
