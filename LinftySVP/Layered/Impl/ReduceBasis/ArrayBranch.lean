import LinftySVP.Layered.Impl.ReduceBasis.ArrayCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

/-- Test two caller words with one real subtraction and a positive branch. -/
def testLess (a b : Port) (yes no : Text) : Text := .seq (block [.sub 130 b.reg a.reg]) (.ifPos 130 yes no)

theorem testLess_run {K} (l : Layout K) (h : Headers) (s : Grid K) (a b : Port) (x y : ℤ)
    (ha : h a=some x) (hb : h b=some y) {yes no : Text} {out : Grid K}
    (left : x<y → Nonempty (Row l h yes s out)) (right : ¬x<y → Nonempty (Row l h no s out)) :
    Nonempty (Row l h (testLess a b yes no) s out) := by
  let src := l.store h s
  let dst := l.store h out
  let ops : Ops := [.sub 130 b.reg a.reg]
  let z := y-x
  have ok : Ready ops src := by simp [ops,src,Ready,access,access.bin,Access.ready,Named.Op.lower,bank,word,ha,hb]
  have eq : outBlock ops src=Put src 130 z := by simp [ops,src,z,outBlock,after,access,access.bin,word,hb,ha]
  let setup : Path (block ops) src (Put src 130 z) := eq ▸ blockPath _ _ ok
  have sub := Included.add z (l.publicStore h s 130 (by decide))
  suffices br : Nonempty (Path (.ifPos 130 yes no) (Put src 130 z) dst) from ⟨setup.seq (Classical.choice br)⟩
  by_cases lt : x<y
  · obtain ⟨f⟩ := left lt
    refine ⟨⟨(⟨1,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩⟩
    intro w m room rep
    obtain ⟨⟨cap,width⟩,fit⟩ := Budget.fits_join.mp room
    have vr : m 130=z := rep 130 z (by simp [Put])
    obtain ⟨v,k,st,bd,fr,done⟩ := (f.pre sub).run w m fit rep
    exact ⟨v,_,Steps.ifTrue (by change 0 < m 130; rw [vr]; dsimp [z]; omega) cap (vr ▸ width) st,
      Nat.add_le_add_left bd 1,fr,done⟩
  · obtain ⟨f⟩ := right lt
    refine ⟨⟨(⟨3,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩⟩
    intro w m room rep
    obtain ⟨⟨cap,width⟩,fit⟩ := Budget.fits_join.mp room
    have vr : m 130=z := rep 130 z (by simp [Put])
    obtain ⟨v,k,st,bd,fr,done⟩ := (f.pre sub).run w m fit rep
    have reset := (SameOutside.refl temps v).update (show ctl∈temps by simp [temps]) 1
    refine ⟨_,_,Steps.ifFalse (by change ¬0 < m 130; rw [vr]; dsimp [z]; omega) cap (vr ▸ width) st,?_,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,represents_frame (l.publicStore h out) done reset⟩
    change k ≤ f.budget.steps at bd
    change _ ≤ 3+f.budget.steps; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
