import LinftySVP.Layered.Impl.ReduceBasis.ArrayBranch

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

/-- Branch rule for different source and result headers, including the
compiler's control transfer after the nonpositive arm. -/
theorem conditional {s u : Store} (r : Reg) (x : ℤ) (v : s r.val=some x) (hole : u ctl=none)
    {yes no : Text} (on : 0<x → Nonempty (Path yes s u)) (off : ¬0<x → Nonempty (Path no s u)) :
    Nonempty (Path (.ifPos r yes no) s u) := by
  by_cases h : 0<x
  · obtain ⟨f⟩ := on h
    refine ⟨⟨(⟨1,257,bits x⟩ : Budget).join f.budget,f.changes,?_⟩⟩
    intro w m fit rep
    obtain ⟨⟨cap,wide⟩,hw⟩ := Budget.fits_join.mp fit
    obtain ⟨t,k,path,bd,fr,done⟩ := f.run w m hw rep
    have val := rep _ _ v
    exact ⟨t,_,Steps.ifTrue (val ▸ h) cap (val ▸ wide) path,Nat.add_le_add_left bd _,fr,done⟩
  · obtain ⟨f⟩ := off h
    refine ⟨⟨(⟨3,257,bits x⟩ : Budget).join f.budget,f.changes,?_⟩⟩
    intro w m fit rep
    obtain ⟨⟨cap,wide⟩,hw⟩ := Budget.fits_join.mp fit
    obtain ⟨t,k,path,bd,fr,done⟩ := f.run w m hw rep
    have val := rep _ _ v
    refine ⟨_,_,Steps.ifFalse (val ▸ h) cap (val ▸ wide) path,by change _≤3+f.budget.steps; omega,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,?_⟩
    intro i z hz
    by_cases eq : i=ctl
    · subst i; simp [hole] at hz
    · simpa [Finsupp.update_apply,eq] using done i z hz

theorem comparePath {K} (l : Layout K) (h : Headers) (a : Grid K) (i j : Port) (x y : ℤ)
    (hx : h i=some x) (hy : h j=some y) {t f : Text} {u : Store} (hole : u ctl=none)
    (yes : x<y → Nonempty (Path t (l.store h a) u)) (no : ¬x<y → Nonempty (Path f (l.store h a) u)) :
    Nonempty (Path (testLess i j t f) (l.store h a) u) := by
  let ops : Ops := [.sub 130 j.reg i.reg]
  have ok : Ready ops (l.store h a) := by simp [ops,Ready,access,access.bin,Access.ready,Named.Op.lower,bank,word,hx,hy]
  have out : outBlock ops (l.store h a)=Put (l.store h a) 130 (y-x) := by simp [ops,outBlock,after,access,access.bin,word,hx,hy]
  let start := out ▸ blockPath _ _ ok
  let inc := Included.add (y-x) (l.publicStore h a 130 (by decide))
  obtain ⟨branch⟩ := conditional (s := Put (l.store h a) 130 (y-x)) (u := u) 130 (y-x) (by simp [Put]) hole
    (fun on => ⟨(Classical.choice (yes (by omega))).pre inc⟩) (fun off => ⟨(Classical.choice (no (by omega))).pre inc⟩)
  exact ⟨start.seq branch⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
