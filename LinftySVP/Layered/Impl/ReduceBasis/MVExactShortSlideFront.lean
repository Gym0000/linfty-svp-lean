import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortCalledShell

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort PointerChart

def slideFront := seqs SlideInner.texts
private def initial : Row :=
  [(3,PointerChart.frame 0),(268,PointerChart.frame 96),(273,PointerChart.literal 0)] ++
    [257,258,262].map (fun i => (i,⟨.positive,.any,false⟩)) ++
    [259,267,271,272].map (fun i => (i,⟨.address,.any,false⟩))

private def candidate : PointerChart.Tree := eval% (let a := inferBorrowed (fragment ctl (lowered slideFront) 0) initial; PointerChart.pack a a.size.size 0 1)
private theorem valid : VisitAccess.verifyRows (borrowedAt candidate.read) 0 (fragment ctl (lowered slideFront) 0)=true := by
  decide +kernel

theorem slideFrontFixed {m d k qs} (l : Layout m d k qs) (D : Mat m d)
    (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) {u v w j} (h : Known (childInputs l D) u)
    (st : Steps w slideFront u v j) : PlacedFixed slideFront u j := by
  have high : 257 < l.work := by short_layout l
  apply borrowedFixed (T := candidate.read) high (by decide +kernel) valid _ st
  change Row.Holds l.work initial u
  simp only [childInputs,known_cons,known_nil,and_true,reg,field,scalar_holds,Nat.add_zero] at h
  intro i v hit _
  simp only [initial,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp [Value.Valid,Floor.Valid,Tag.Valid,loc,PointerChart.frame,PointerChart.literal]
  all_goals short_layout l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Call
